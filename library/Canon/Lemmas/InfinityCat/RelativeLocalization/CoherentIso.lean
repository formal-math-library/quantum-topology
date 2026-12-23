import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Extension along the coherent isomorphism

A map on `J ⊗ K₀ ∪ Δ[1] ⊗ K` into a quasicategory, where `J` is the coherent isomorphism, whose
edges along `Δ[1]` at the vertices of `K` are invertible, extends to `J ⊗ K`: the coherent
isomorphism contracts to its source compatibly with its edge, so this is a case of the extension
of homotopies along invertible edges (Joyal; Lurie, *Higher topos theory*, 3.1.1).

## Main results

* `InfinityCat.exists_extension_of_contraction`: extension along an interval to whose source its
  ambient simplicial set contracts.
* `InfinityCat.exists_extension_coherentIso`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {E K J : SSet.{u}} [Quasicategory E]

/-- A map on `J ⊗ K₀ ∪ Δ[1] ⊗ K` whose edges at the vertices of `K` are invertible extends to
`J ⊗ K` if `e : Δ[1] ⟶ J` is a monomorphism bijective on vertices and `J` contracts to the source
of `e` by the minimum on `Δ[1]`. -/
theorem exists_extension_of_contraction (e : (Δ[1] : SSet.{u}) ⟶ J) [Mono e]
    (hsurj : Function.Surjective (e.app (op ⦋0⦌))) (c : Δ[1] ⊗ J ⟶ J)
    (hc : ∀ d (s t : (Δ[1] : SSet.{u}).obj d), ∃ r : (Δ[1] : SSet.{u}).obj d,
      e.app d r = c.app d (s, e.app d t) ∧
        ∀ l, stdSimplex.asOrderHom r l = stdSimplex.asOrderHom s l ⊓ stdSimplex.asOrderHom t l)
    (hc₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 J) ≫ c =
      const (stdSimplex.obj₀Equiv.symm 0) ≫ e)
    (hc₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 J) ≫ c = 𝟙 J)
    (K₀ : K.Subcomplex) (U : J ⊗ (K₀ : SSet.{u}) ⟶ E) (V : Δ[1] ⊗ K ⟶ E)
    (hUV : (Δ[1] : SSet.{u}) ◁ K₀.ι ≫ V = e ▷ (K₀ : SSet.{u}) ≫ U)
    (hV : ∀ k : K _⦋0⦌, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ V))) :
    ∃ G : J ⊗ K ⟶ E, J ◁ K₀.ι ≫ G = U ∧ e ▷ K ≫ G = V := by
  let P : (J ⊗ K).Subcomplex := K₀.preimage (snd _ _)
  let Q : (J ⊗ K).Subcomplex := Subcomplex.range (e ▷ K)
  have : Mono (e ▷ K) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun a b h => Prod.ext
      (((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app e).1 inferInstance d))
        (congrArg Prod.fst h)) (congrArg Prod.snd h :)
  let fP : (P : SSet.{u}) ⟶ E :=
    lift (P.ι ≫ fst _ _) (Subcomplex.lift (P.ι ≫ snd _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2)) ≫ U
  let fQ : (Q : SSet.{u}) ⟶ E := inv (Subcomplex.toRange (e ▷ K)) ≫ V
  have hQ : ∀ d (x : (Δ[1] ⊗ K : SSet.{u}).obj d),
      fQ.app d ⟨(e ▷ K).app d x, ⟨x, rfl⟩⟩ = V.app d x := fun d x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (IsIso.hom_inv_id_assoc (Subcomplex.toRange (e ▷ K)) V) d) x
  obtain ⟨F, hFP, hFQ⟩ := exists_desc_sup P Q fP fQ fun d y hy hy' => by
    obtain ⟨x, rfl⟩ := hy'
    refine Eq.trans ?_ (hQ d x).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hUV d)
      ((x.1, ⟨x.2, hy⟩) : (Δ[1] ⊗ (K₀ : SSet.{u})).obj d)).symm
  let A := P ⊔ Q
  have hA : ∀ b : (J ⊗ K) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    obtain ⟨t, ht⟩ := hsurj b.1
    exact Or.inr ⟨(t, b.2), Prod.ext ht rfl⟩
  let C : Δ[1] ⊗ (J ⊗ K) ⟶ J ⊗ K :=
    lift ((Δ[1] : SSet.{u}) ◁ fst _ _ ≫ c) (snd _ _ ≫ snd _ _)
  have hC : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ A.ι ≫ C) ≤ A := by
    rintro d _ ⟨⟨s, y, hy | ⟨⟨t, k⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl hy
    · obtain ⟨r, hr, -⟩ := hc d s t
      exact Or.inr ⟨(r, k), Prod.ext hr rfl⟩
  have hC₀ : Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (J ⊗ K)) ≫ C) ≤ A := by
    rintro d _ ⟨⟨j, k⟩, rfl⟩
    exact Or.inr ⟨((const (stdSimplex.obj₀Equiv.symm 0) : J ⟶ Δ[1]).app d j, k),
      Prod.ext (by exact (ConcreteCategory.congr_hom (NatTrans.congr_app hc₀ d) j).symm) rfl⟩
  obtain ⟨L, hL, -⟩ := exists_extension_zero_of_invertible A hA (Subcomplex.lift _ hC ≫ F)
    (Subcomplex.lift _ hC₀ ≫ F)
    (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ F) ((cancel_mono A.ι).1 ?_)
      simp only [Category.assoc, Subcomplex.lift_ι]
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl)
    (fun n b _ _ => by
      obtain ⟨⟨j, k⟩, hjk⟩ : ∃ v, v = (J ⊗ K).map
          (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b := ⟨_, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj j
      obtain ⟨r, hr, hr'⟩ := hc _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) ((Δ[1] : SSet.{u}).σ 0 t)
      have hE : ∀ y : (A : SSet.{u}) _⦋0⦌, y.1 = (e.app _ t, k) →
          SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const y) ≫ Subcomplex.lift _ hC ≫ F) =
            V.app _ (r, K.σ 0 k) := fun y hy => by
        refine Eq.trans ?_ ((hFQ _ _ ⟨(r, K.σ 0 k), rfl⟩).trans (hQ _ _))
        rw [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const]
        refine congrArg (F.app _) (Subtype.ext (Prod.ext ?_ ?_))
        · refine Eq.trans ?_ hr.symm
          refine congrArg (fun z => c.app _ (_, z)) ?_
          exact (congrArg (J.σ 0) (congrArg Prod.fst hy)).trans (σ_naturality_apply e 0 t).symm
        · exact congrArg (K.σ 0) (congrArg Prod.snd hy :)
      refine cast (congrArg E.IsInvertibleEdge (hE ⟨_, hA _⟩ hjk.symm).symm) ?_
      have hσ : ∀ (z : (Δ[1] : SSet.{u}) _⦋0⦌) (l : Fin 2),
          stdSimplex.asOrderHom (m := op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 z) l =
            stdSimplex.asOrderHom z 0 := fun z l =>
        congrArg (stdSimplex.asOrderHom z) (Subsingleton.elim (α := Fin 1) _ _)
      by_cases ht : stdSimplex.asOrderHom t 0 = 1
      · have hr₁ : r = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := stdSimplex.ext _ _ fun l =>
          (hr' l).trans (inf_eq_left.2 (le_of_le_of_eq (Fin.le_last _) ((hσ t l).trans ht).symm))
        rw [hr₁]
        have h := hV k
        rwa [SSet.yonedaEquiv_comp, yonedaEquiv_lift_id_const] at h
      · have ht₀ : stdSimplex.asOrderHom t 0 = 0 :=
          (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right ht
        have hr₁ : r = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0) :=
          stdSimplex.ext _ _ fun l => by
            change stdSimplex.asOrderHom r l =
              stdSimplex.asOrderHom.{u} (m := op ⦋1⦌) ((Δ[1] : SSet.{u}).σ 0 _) l
            rw [hr' l, hσ t l, hσ, ht₀]
            exact inf_eq_right.2 (Fin.zero_le _)
        rw [hr₁]
        refine ⟨(Edge.InvStruct.invStructId
          (V.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, k))).ofEq ?_⟩
        exact (σ_naturality_apply V 0
          ((stdSimplex.obj₀Equiv.symm 0, k) : (Δ[1] ⊗ K : SSet.{u}) _⦋0⦌)).symm)
  let one : J ⊗ K ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm 1)
  have hone : A.ι ≫ lift one (𝟙 _) ≫ L = F := by
    have h : A.ι ≫ lift one (𝟙 _) = lift (A.ι ≫ one) (𝟙 _) ≫ (Δ[1] : SSet.{u}) ◁ A.ι := by
      simp
    rw [reassoc_of% h, hL, ← Category.assoc]
    refine (congrArg (· ≫ F) ((cancel_mono A.ι).1 ?_)).trans (Category.id_comp F)
    rw [Category.assoc, Subcomplex.lift_ι]
    refine Eq.trans ?_ (Category.id_comp A.ι).symm
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    exact Prod.ext (by exact ConcreteCategory.congr_hom (NatTrans.congr_app hc₁ d) y.1.1) rfl
  refine ⟨lift one (𝟙 _) ≫ L, ?_, ?_⟩
  · ext d ⟨j, k, hk⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hone d)
      ⟨(j, k), Or.inl hk⟩).trans (hFP _ _ hk)
  · ext d x
    exact ((ConcreteCategory.congr_hom (NatTrans.congr_app hone d)
      ⟨(e ▷ K).app d x, Or.inr ⟨x, rfl⟩⟩).trans (hFQ _ _ ⟨x, rfl⟩)).trans (hQ d x)

/-- The forward edge of the coherent isomorphism, as a map from the interval. -/
noncomputable abbrev forwardEdge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- The contraction of the coherent isomorphism to its source. -/
def contractToSource : (Δ[1] ⊗ coherentIso.{u} : SSet.{u}) ⟶ coherentIso.{u} where
  app d := ↾fun x =>
    { obj := fun l => if stdSimplex.asOrderHom x.1 l = 0 then WalkingIso.zero else x.2.obj l
      map := fun _ => Unit.unit }
  naturality _ _ _ := rfl

/-- **Extension along the coherent isomorphism.** -/
theorem exists_extension_coherentIso (K₀ : K.Subcomplex)
    (U : coherentIso.{u} ⊗ (K₀ : SSet.{u}) ⟶ E) (V : Δ[1] ⊗ K ⟶ E)
    (hUV : (Δ[1] : SSet.{u}) ◁ K₀.ι ≫ V = forwardEdge ▷ (K₀ : SSet.{u}) ≫ U)
    (hV : ∀ k : K _⦋0⦌, E.IsInvertibleEdge (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const k) ≫ V))) :
    ∃ G : coherentIso.{u} ⊗ K ⟶ E,
      coherentIso.{u} ◁ K₀.ι ≫ G = U ∧ forwardEdge ▷ K ≫ G = V := by
  let f : Fin 2 → WalkingIso.{u} := ![WalkingIso.zero, WalkingIso.one]
  have hobj : ∀ d (t : (Δ[1] : SSet.{u}).obj d) l,
      (forwardEdge.app d t).obj l = f (stdSimplex.asOrderHom t l) := fun d t l => by
    change (coherentIso.hom.edge : ComposableArrows WalkingIso.{u} 1).obj
      (stdSimplex.asOrderHom t l) = _
    generalize stdSimplex.asOrderHom t l = a
    fin_cases a <;> rfl
  have ext' : ∀ {d : SimplexCategoryᵒᵖ} {y y' : coherentIso.{u}.obj d},
      (∀ l, y.obj l = y'.obj l) → y = y' := fun h =>
    CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  have hf : Function.Injective f := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd (congrArg WalkingIso.equivBool h) Bool.false_ne_true |
        exact absurd (congrArg WalkingIso.equivBool h).symm Bool.false_ne_true
  have : Mono forwardEdge.{u} := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun a b h => stdSimplex.ext _ _ fun l => hf
      ((hobj d a l).symm.trans ((congrArg (fun z => z.obj l) h).trans (hobj d b l)))
  refine exists_extension_of_contraction forwardEdge (fun j => ?_) contractToSource
    (fun d s t => ⟨stdSimplex.objMk ((stdSimplex.asOrderHom s) ⊓ (stdSimplex.asOrderHom t)),
      ext' fun l => ?_, fun _ => rfl⟩) ?_ ?_ K₀ U V hUV hV
  · obtain ⟨c, rfl⟩ : ∃ c, ComposableArrows.mk₀ c = j := ⟨j.obj 0, ComposableArrows.ext₀ rfl⟩
    induction c
    · exact ⟨stdSimplex.obj₀Equiv.symm 0, ext' fun l => by rw [hobj]; rfl⟩
    · exact ⟨stdSimplex.obj₀Equiv.symm 1, ext' fun l => by rw [hobj]; rfl⟩
  · rw [hobj]
    change f (stdSimplex.asOrderHom s l ⊓ stdSimplex.asOrderHom t l) =
      if stdSimplex.asOrderHom s l = 0 then WalkingIso.zero else (forwardEdge.app d t).obj l
    rw [hobj]
    generalize stdSimplex.asOrderHom s l = a
    generalize stdSimplex.asOrderHom t l = b
    fin_cases a <;> fin_cases b <;> rfl
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ext' fun l =>
      Eq.trans ?_ (hobj d ((const (stdSimplex.obj₀Equiv.symm 0) :
        coherentIso.{u} ⟶ Δ[1]).app d x) l).symm
    change (if (0 : Fin 2) = 0 then WalkingIso.zero else x.obj l) = f 0
    rfl
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ext' fun l => ?_
    change (if (1 : Fin 2) = 0 then WalkingIso.zero else x.obj l) = x.obj l
    rfl

end InfinityCat
