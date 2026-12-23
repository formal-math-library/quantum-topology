import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LinearConservative

/-!
# Invertibility of transformations into a module over a symmetric monoidal infinity-category

A transformation over the sets with marked points and over the algebra, between maps that keep
coCartesian edges, into a module over a symmetric monoidal infinity-category is invertible as soon
as its components at the objects over the empty set are: an object over `{1, …, n}` has a
coCartesian edge that forgets all points, both maps keep it coCartesian, and the Segal equivalence
of the target reflects invertibility.

See more: Lurie, *Higher algebra*, Sections 4.2.2 and 4.5.1.

## Main results

* `InfinityCat.IsCommutativeModule.isInvertibleEdge_of_square`: invertibility is detected on the
  object that is left when all points are forgotten.
* `InfinityCat.IsCommutativeModule.isInvertibleEdge_component_of_forgetEdge`: invertibility of a
  component from that at the object left when all points are forgotten.
* `InfinityCat.IsCommutativeModule.isInvertibleTransformation_of_underlying`: the criterion for
  transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff)

namespace InfinityCat

/-- A renaming of the marked points sends forgetting all points to forgetting all points. -/
theorem NMarked.relabel_forgetEdge {ι κ : Type} (φ : ι → Option κ) (n : ℕ) :
    (NMarked.relabel.{u} φ).app _ (NMarked.forgetEdge ι n).edge =
      (NMarked.forgetEdge κ n).edge :=
  (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (funext fun _ => rfl))

/-- Every object of the marked sets is some `{1, …, n}`. -/
theorem NMarked.exists_pt_eq {ι : Type} (v : (NMarked.{u} ι) _⦋0⦌) :
    ∃ n : ℕ, NMarked.pt n = v :=
  ⟨(nerveEquiv v).card, nerveEquiv.injective ((nerveEquiv.apply_symm_apply _).trans rfl)⟩

variable {V E M : SSet.{u}} {q : V ⟶ NFin.{u}} {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

/-- In a module over a symmetric monoidal infinity-category an edge over an identity of the marked
sets whose image in the algebra is invertible is itself invertible if it completes a square of
coCartesian edges that forget all points with an invertible edge. -/
theorem IsCommutativeModule.isInvertibleEdge_of_square (hE : IsCommutativeModule q sE rE)
    [Quasicategory E] {n : ℕ} {a a' b b' : E _⦋0⦌} {l : Edge a a'} {e : Edge a b}
    {e' : Edge a' b'} {t : Edge b b'} (hl : IsInvertibleEdge (l.map rE))
    (hls : sE.app _ l.edge = (NMarked Unit).σ 0 (NMarked.pt n))
    (he : IsCoCartesianEdge sE e.edge) (he' : IsCoCartesianEdge sE e'.edge)
    (hpe : sE.app _ e.edge = (NMarked.forgetEdge Unit n).edge)
    (hpe' : sE.app _ e'.edge = (NMarked.forgetEdge Unit n).edge)
    (hpt : sE.app _ t.edge = (NMarked Unit).σ 0 (NMarked.pt 0))
    (hsq : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk t.toTruncated =
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated)
    (ht : IsInvertibleEdge t) : IsInvertibleEdge l := by
  have := hE.isCoCartesianFibration.1
  have := hE.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre sE (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  let v := NMarked.pt.{u} (ι := Unit) n
  obtain ⟨F, ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩, heq⟩ := hE.segal n
  let l₁ : (fibre sE v : SSet.{u}) _⦋1⦌ :=
    ⟨l.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hls⟩
  let x : (fibre sE v : SSet.{u}) _⦋0⦌ :=
    ⟨a, by rw [vertex_mem_fibre_iff, ← l.src_eq, δ_naturality_apply, hls]
           exact δ_comp_σ_succ_apply (0 : Fin 1) _⟩
  let y : (fibre sE v : SSet.{u}) _⦋0⦌ :=
    ⟨a', by rw [vertex_mem_fibre_iff, ← l.tgt_eq, δ_naturality_apply, hls]
            exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _⟩
  let ε : Edge x y := Edge.mk l₁ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq)
  have : Quasicategory (fibre q (NMarked.collapse.app _ v) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory ((fibre q (NMarked.collapse.app _ v) : SSet.{u}) ⊗
      (fibre sE (NMarked.pt 0) : SSet.{u})) := heq.2.1
  have hF : IsInvertibleEdge (ε.map F) := by
    let s' : E ⟶ nerve (MarkedFin.{u} Unit) := sE
    have : InnerFibration s' := hE.isCoCartesianFibration.1
    exact IsAssociatedFunctor.isInvertibleEdge_map (p := s') ⟨H, ⟨hH, hHc⟩, H₀, H₁⟩ ε (l := l)
      (r := t) he he' hpe hpe' rfl hpt hsq ((isInvertibleEdge_iff_edge t).1 ht)
  have hpair : IsInvertibleEdge
      (ε.map (lift (fibreMapOver NMarked.collapse rE hE.comp_eq v) F)) := by
    refine IsInvertibleEdge.of_prod ?_ ?_
    · obtain ⟨f, hf, hfi⟩ := exists_invertible_fibre_edge (q := q) hl
        (s := NMarked.collapse.app _ v) (by
          rw [Edge.map_edge, ← NatTrans.comp_app_apply, hE.comp_eq, NatTrans.comp_app_apply, hls,
            σ_naturality_apply])
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' f) (Subtype.ext hf) hfi
    · exact isInvertibleEdge_of_edge_eq (f := ε.map F) rfl hF
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' l.edge) rfl ((isInvertibleEdge_iff_edge _).2
    (LocalizationExistence.isInvertibleEdge_app (fibre sE v).ι
      ((isInvertibleEdge_iff_edge ε).1 (heq.isInvertibleEdge_of_map ε hpair))))

/-- A transformation into a module over the marked sets and over the algebra is invertible at an
object with an edge that forgets all points, sent by both ends to coCartesian edges, as soon as it
is at the end of that edge. -/
theorem IsCommutativeModule.isInvertibleEdge_component_of_forgetEdge
    (hE : IsCommutativeModule q sE rE) [Quasicategory E] (sM : M ⟶ NMarked.{u} Unit) (rM : M ⟶ V)
    (h : M ⊗ Δ[1] ⟶ E) (hs : h ≫ sE = fst M Δ[1] ≫ sM) (hr : h ≫ rE = fst M Δ[1] ≫ rM)
    {x x₀ : M _⦋0⦌} (c : Edge x x₀) {n : ℕ}
    (hc : sM.app _ c.edge = (NMarked.forgetEdge Unit n).edge)
    (h₀ : IsCoCartesianEdge sE ((ι₀ ≫ h).app _ c.edge))
    (h₁ : IsCoCartesianEdge sE ((ι₁ ≫ h).app _ c.edge))
    (hx₀ : IsInvertibleEdge (component h rfl rfl x₀)) :
    IsInvertibleEdge (component h rfl rfl x) := by
  have hover : ∀ k : M _⦋0⦌, rE.app _ (component h rfl rfl k).edge = V.σ 0 (rM.app _ k) ∧
      sE.app _ (component h rfl rfl k).edge = (NMarked Unit).σ 0 (sM.app _ k) := fun k => by
    constructor
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, hr, lift_fst_assoc, const_comp]
      exact const_app_one (A := (Δ[1] : SSet.{u})) (rM.app _ k) (SSet.yonedaEquiv (𝟙 _))
    · refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, hs, lift_fst_assoc, const_comp]
      exact const_app_one (A := (Δ[1] : SSet.{u})) (sM.app _ k) (SSet.yonedaEquiv (𝟙 _))
  have hK : ∀ {K : M ⟶ E}, K ≫ sE = sM → sE.app _ (K.app _ c.edge) =
      (NMarked.forgetEdge Unit n).edge := fun hK => by
    rw [← NatTrans.comp_app_apply, hK, hc]
  have hsM : ∀ (i : Fin 2) (k : M _⦋0⦌), k = M.δ i c.edge →
      sM.app _ k = (NMarked Unit).δ i (NMarked.forgetEdge Unit n).edge := fun i k hk => by
    rw [hk, δ_naturality_apply, hc]
  refine hE.isInvertibleEdge_of_square (n := n) (e := c.map (ι₀ ≫ h)) (e' := c.map (ι₁ ≫ h))
    (t := component h rfl rfl x₀)
    (isInvertibleEdge_of_edge_eq (f := Edge.id (rM.app _ x)) (hover x).1.symm
      (isInvertibleEdge_id _)) ?_ h₀ h₁ (hK (by rw [Category.assoc, hs, ι₀_fst_assoc]))
    (hK (by rw [Category.assoc, hs, ι₁_fst_assoc])) ?_
    (homMk_component_square h rfl rfl c).symm hx₀
  · rw [(hover x).2, hsM 1 x c.src_eq.symm, (NMarked.forgetEdge Unit n).src_eq]
  · rw [(hover x₀).2, hsM 0 x₀ c.tgt_eq.symm, (NMarked.forgetEdge Unit n).tgt_eq]

/-- A transformation over the marked sets and over the algebra, between maps into a module that
keep coCartesian edges, is invertible as soon as its components at the objects over the empty set
are.  The source may have more marked points, a renaming `φ` saying how they are sent. -/
theorem IsCommutativeModule.isInvertibleTransformation_of_underlying
    (hE : IsCommutativeModule q sE rE) [Quasicategory E] {ι : Type} (φ : ι → Option Unit)
    {t : M ⟶ NMarked.{u} ι} (ht : IsCoCartesianFibration t) (rM : M ⟶ V)
    (h : M ⊗ Δ[1] ⟶ E) (hs : h ≫ sE = fst M Δ[1] ≫ t ≫ NMarked.relabel φ)
    (hr : h ≫ rE = fst M Δ[1] ≫ rM)
    (h₀ : ∀ e, IsCoCartesianEdge t e → IsCoCartesianEdge sE ((ι₀ ≫ h).app _ e))
    (h₁ : ∀ e, IsCoCartesianEdge t e → IsCoCartesianEdge sE ((ι₁ ≫ h).app _ e))
    (h0 : ∀ m : (fibre t (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
      IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const m.1) (𝟙 Δ[1]) ≫ h)))) :
    IsInvertibleTransformation h := by
  refine (isInvertibleTransformation_iff h rfl rfl).2 fun x => ?_
  obtain ⟨n, hn⟩ := NMarked.exists_pt_eq (t.app _ x)
  obtain ⟨c, hc₁, hc, hcc⟩ := ht.2 x (NMarked.forgetEdge ι n).edge
    ((NMarked.forgetEdge ι n).src_eq.trans hn)
  have hm : M.δ 0 c ∈ (fibre t (NMarked.pt 0)).obj (op ⦋0⦌) := by
    rw [vertex_mem_fibre_iff, δ_naturality_apply, hc]
    exact (NMarked.forgetEdge ι n).tgt_eq
  let ec : Edge x (M.δ 0 c) := Edge.mk c hc₁ rfl
  refine (isInvertibleEdge_iff_isIso_class _).1 (hE.isInvertibleEdge_component_of_forgetEdge
    (t ≫ NMarked.relabel φ) rM h hs hr ec (n := n) ?_ (h₀ c hcc) (h₁ c hcc)
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (h0 ⟨_, hm⟩)))
  rw [NatTrans.comp_app_apply, show ec.edge = c from rfl, hc]
  exact NMarked.relabel_forgetEdge φ n

end InfinityCat
