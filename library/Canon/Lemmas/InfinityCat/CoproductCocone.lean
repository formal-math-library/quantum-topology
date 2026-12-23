/-
Coproducts in an infinity-category as initial objects under a pair of objects.
-/
import Canon.Lemmas.FurtherTheory.ProductTensor.DiscreteFamily
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.Slice

/-!
# Coproducts as initial objects under a pair

The slice under a pair of objects is the fibre product of the slices under the two objects.  So two
edges with a common target form a colimit cocone exactly when they are a strongly initial object of
this fibre product.  In a full part of a quasicategory colimits are the same as in the whole, if the
whole has one with apex in that part.

## Main definitions and results

* `InfinityCat.altSlice.ofEdge`: an edge, as an object of the slice under its source.
* `InfinityCat.DiscreteDiagram.isColimitCocone_family_iff`: coproducts as initial objects.
* `InfinityCat.DiscreteDiagram.exists_edges_eq`: objects of the fibre product are pairs of edges.
* `InfinityCat.isColimitCocone_comp_fullSubcomplex_ι_iff`: colimits in a full part.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X : SSet.{u}}

/-- The source of an edge, as a value of its map. -/
theorem symm_edge_app_zero {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = a :=
  ((δ_one_yonedaEquiv _).symm.trans (by simp)).trans e.src_eq

/-- The target of an edge, as a value of its map. -/
theorem symm_edge_app_one {a b : X _⦋0⦌} (e : Edge a b) :
    (yonedaEquiv.symm e.edge).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = b :=
  ((δ_zero_yonedaEquiv _).symm.trans (by simp)).trans e.tgt_eq

/-- The object of the slice under `a` given by an edge out of `a`. -/
def altSlice.ofEdge {a b : X _⦋0⦌} (e : Edge a b) :
    (altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ :=
  altSlice.coconeVertexOf (snd _ _ ≫ yonedaEquiv.symm e.edge) b
    (by rw [ι₀_snd_assoc, const_comp, symm_edge_app_zero])
    (by rw [ι₁_snd_assoc, const_comp, symm_edge_app_one])

/-- Every object of the slice under `a` is given by an edge out of `a`. -/
theorem altSlice.exists_ofEdge_eq {a b : X _⦋0⦌}
    (s : (altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌)
    (hs : (altSlice.forget _).app _ s = b) : ∃ e : Edge a b, altSlice.ofEdge e = s := by
  obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
  obtain rfl : v = SSet.const b := by
    rw [← SSet.yonedaEquiv_symm_zero, ← hs]
    exact (Equiv.symm_apply_apply _ _).symm
  let z : (Δ[0] ⊗ Δ[0] : SSet.{u}) _⦋0⦌ :=
    (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)
  let f : Δ[1] ⟶ X := CartesianMonoidalCategory.lift (SSet.const z) (𝟙 _) ≫ G
  have hG : snd _ _ ≫ f = G := by
    ext d q
    exact congrArg (fun y => G.app d (y, q.2)) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨Edge.mk (yonedaEquiv f) ((δ_one_yonedaEquiv _).trans ?_)
    ((δ_zero_yonedaEquiv _).trans ?_), Subtype.ext (Prod.ext ?_ rfl)⟩
  · exact (congrArg (fun φ : Δ[0] ⊗ Δ[0] ⟶ X => φ.app _ z) h₀).trans (SSet.const_app_vertex _ _)
  · exact (congrArg (fun φ : Δ[0] ⊗ Δ[0] ⟶ X => φ.app _ z) h₁).trans (SSet.const_app_vertex _ _)
  · refine Eq.trans ?_ hG
    change (fst _ _ ▷ Δ[1]) ≫ snd _ _ ≫ yonedaEquiv.symm (yonedaEquiv f) = _
    rw [Equiv.symm_apply_apply, whiskerRight_snd_assoc]

/-- The objects under `a`, projected to their targets. -/
abbrev altSlice.forgetAt (a : X _⦋0⦌) :
    altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ X) ⟶ X :=
  altSlice.forget _

namespace DiscreteDiagram

open altSlice (forgetAt)

variable {p : sset (ULift.{u} (Fin 2)) ⟶ X} {a : Fin 2 → X _⦋0⦌}

/-- The slice under a pair of objects projects to the slice under one of them. -/
def sliceMember (hp : ∀ i, p.app (op ⦋0⦌) ⟨i⟩ = a i) (i : Fin 2) :
    altSlice p ⟶ altSlice (SSet.const (a i) : (Δ[0] : SSet.{u}) ⟶ X) where
  app n := ↾fun s => ⟨⟨(((SSet.const (⟨i⟩ : ULift (Fin 2)) : (Δ[0] : SSet.{u}) ⟶ _) ▷
      SSet.stdSimplex.obj n.unop) ▷ Δ[1]) ≫ s.1.1, s.1.2⟩, by
    constructor
    · rw [SSet.ι₀_comp_assoc, s.2.1, whiskerRight_fst_assoc, const_comp, hp]
    · rw [SSet.ι₁_comp_assoc, s.2.2, whiskerRight_snd_assoc]⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext (Prod.ext ?_ rfl)
    rfl

/-- The slice under a pair of objects maps to the fibre product of the slices. -/
def slicePair (hp : ∀ i, p.app (op ⦋0⦌) ⟨i⟩ = a i) :
    altSlice p ⟶ pullback (forgetAt (a 0)) (forgetAt (a 1)) :=
  pullback.lift (sliceMember hp 0) (sliceMember hp 1) rfl

/-- The first component of an object under a pair. -/
theorem slicePair_app_fst (hp : ∀ i, p.app (op ⦋0⦌) ⟨i⟩ = a i) {n : ℕ} (s : (altSlice p) _⦋n⦌) :
    (pullback.fst (forgetAt (a 0)) (forgetAt (a 1))).app _ ((slicePair hp).app _ s) =
      (sliceMember hp 0).app _ s :=
  congrArg (fun φ : altSlice p ⟶ altSlice _ => φ.app _ s) (pullback.lift_fst _ _ _)

/-- The second component of an object under a pair. -/
theorem slicePair_app_snd (hp : ∀ i, p.app (op ⦋0⦌) ⟨i⟩ = a i) {n : ℕ} (s : (altSlice p) _⦋n⦌) :
    (pullback.snd (forgetAt (a 0)) (forgetAt (a 1))).app _ ((slicePair hp).app _ s) =
      (sliceMember hp 1).app _ s :=
  congrArg (fun φ : altSlice p ⟶ altSlice _ => φ.app _ s) (pullback.lift_snd _ _ _)

/-- **The slice under a pair is the fibre product of the slices.** -/
instance isIso_slicePair (hp : ∀ i, p.app (op ⦋0⦌) ⟨i⟩ = a i) : IsIso (slicePair hp) := by
  have : ∀ n, IsIso ((slicePair hp).app n) := by
    rintro ⟨⟨n⟩⟩
    refine (isIso_iff_bijective _).2 ⟨fun s t h => ?_, fun y => ?_⟩
    · have h' : ∀ i, (sliceMember hp i).app _ s = (sliceMember hp i).app _ t := by
        intro i
        fin_cases i
        · exact (slicePair_app_fst hp s).symm.trans
            ((congrArg ((pullback.fst (forgetAt (a 0)) (forgetAt (a 1))).app _) h).trans
              (slicePair_app_fst hp t))
        · exact (slicePair_app_snd hp s).symm.trans
            ((congrArg ((pullback.snd (forgetAt (a 0)) (forgetAt (a 1))).app _) h).trans
              (slicePair_app_snd hp t))
      refine Subtype.ext (Prod.ext ?_ (congrArg (fun s => s.1.2) (h' 0)))
      ext d ⟨⟨⟨i⟩, x⟩, t'⟩
      let z : Δ[n] ⟶ Δ[0] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
      exact congrArg (fun s => s.1.1.app d ((z.app d x, x), t')) (h' i)
    · have hy : ((pullback.snd (forgetAt (a 0)) (forgetAt (a 1))).app _ y).1.2 =
          ((pullback.fst (forgetAt (a 0)) (forgetAt (a 1))).app _ y).1.2 :=
        yonedaEquiv.injective (congrArg (fun φ : pullback (forgetAt (a 0)) (forgetAt (a 1)) ⟶ X =>
          φ.app _ y) pullback.condition.symm)
      let r : ∀ i : Fin 2, (altSlice (SSet.const (a i) : (Δ[0] : SSet.{u}) ⟶ X)) _⦋n⦌ :=
        Fin.cons ((pullback.fst (forgetAt (a 0)) (forgetAt (a 1))).app _ y)
          (Fin.cons ((pullback.snd (forgetAt (a 0)) (forgetAt (a 1))).app _ y) finZeroElim)
      have hr : ∀ i, (r i).1.2 = (r 0).1.2 := by
        intro i
        fin_cases i
        · rfl
        · exact hy
      let G : (sset (ULift.{u} (Fin 2)) ⊗ Δ[n]) ⊗ Δ[1] ⟶ X :=
        FurtherTheory.DiscreteDiagram.cylinder fun i =>
          lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ▷ Δ[1] ≫ (r i.down).1.1
      have hG₀ : ι₀ ≫ G = fst _ _ ≫ p := by
        rw [FurtherTheory.DiscreteDiagram.ι₀_cylinder]
        ext d ⟨⟨i⟩, x⟩
        have h : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[n]) ≫ ι₀ ≫ (r i).1.1 =
            SSet.const (a i) := by
          rw [(r i).2.1, lift_fst_assoc, const_comp, SSet.const_app_vertex]
        exact (congrArg (fun φ : Δ[n] ⟶ X => φ.app d x) h).trans
          (congrArg (fun φ : Δ[n] ⟶ X => φ.app d x) ((const_comp (⟨i⟩ : ULift (Fin 2)) p).trans
            (congrArg SSet.const (hp i)))).symm
      have hG₁ : ι₁ ≫ G = snd _ _ ≫ (r 0).1.2 := by
        rw [FurtherTheory.DiscreteDiagram.ι₁_cylinder]
        ext d ⟨⟨i⟩, x⟩
        have h : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[n]) ≫ ι₁ ≫ (r i).1.1 =
            (r 0).1.2 := by
          rw [(r i).2.2, lift_snd_assoc, Category.id_comp, hr]
        exact congrArg (fun φ : Δ[n] ⟶ X => φ.app d x) h
      have hm : ∀ i, (sliceMember hp i).app _ ⟨⟨G, (r 0).1.2⟩, hG₀, hG₁⟩ = r i := by
        intro i
        refine Subtype.ext (Prod.ext ?_ (hr i).symm)
        ext d ⟨⟨x, y⟩, t⟩
        exact congrArg (fun x => (r i).1.1.app d ((x, y), t)) (SSet.stdSimplex.ext _ _ fun _ =>
          Subsingleton.elim (α := Fin 1) _ _)
      exact ⟨⟨⟨G, (r 0).1.2⟩, hG₀, hG₁⟩, pullback_app_ext ((slicePair_app_fst hp _).trans (hm 0))
        ((slicePair_app_snd hp _).trans (hm 1))⟩
  exact NatIso.isIso_of_isIso_app _

/-- A family of simplices, followed by a map. -/
theorem family_comp {S : Type u} {Y : SSet.{u}} {n : ℕ} (e : S → X _⦋n⦌) (f : X ⟶ Y) :
    family e ≫ f = family fun s => f.app _ (e s) := by
  ext m q
  exact congrArg (fun φ : Δ[n] ⟶ Y => φ.app m q.2) (SSet.yonedaEquiv_symm_comp (e q.1) f)

/-- **A coproduct is an initial object under the pair.**  Two edges with a common target are a
colimit cocone exactly when they are a strongly initial object of the fibre product of the slices
under their sources. -/
theorem isColimitCocone_family_iff {b : X _⦋0⦌} (e : ∀ i, Edge (a i) b)
    {w : (pullback (forgetAt (a 0)) (forgetAt (a 1)) : SSet.{u}) _⦋0⦌}
    (h₀ : (pullback.fst (forgetAt (a 0)) (forgetAt (a 1))).app _ w = altSlice.ofEdge (e 0))
    (h₁ : (pullback.snd (forgetAt (a 0)) (forgetAt (a 1))).app _ w = altSlice.ofEdge (e 1)) :
    IsColimitCocone (family fun i : ULift.{u} (Fin 2) => (e i.down).edge) b ↔
      IsStronglyInitial w := by
  have hb : ι₁ ≫ family (fun i : ULift.{u} (Fin 2) => (e i.down).edge) = SSet.const b :=
    hom_ext fun i => (symm_edge_app_one (e i.down)).trans (SSet.const_app_vertex _ _).symm
  have hp : ∀ i, (ι₀ ≫ family fun i : ULift.{u} (Fin 2) => (e i.down).edge).app (op ⦋0⦌) ⟨i⟩ =
      a i := fun i => symm_edge_app_zero (e i)
  have hi : ∀ i, (sliceMember hp i).app _ (altSlice.coconeVertexOf _ b rfl hb) =
      altSlice.ofEdge (e i) := fun i => Subtype.ext (Prod.ext rfl rfl)
  have hw : (slicePair hp).app _ (altSlice.coconeVertexOf _ b rfl hb) = w :=
    pullback_app_ext ((slicePair_app_fst hp _).trans ((hi 0).trans h₀.symm))
      ((slicePair_app_snd hp _).trans ((hi 1).trans h₁.symm))
  rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ b rfl hb, ← hw,
    isStronglyInitial_app_iff_of_isIso]

/-- Every object of the fibre product of two slices is given by two edges with a common target. -/
theorem exists_edges_eq (w : (pullback (forgetAt (a 0)) (forgetAt (a 1)) : SSet.{u}) _⦋0⦌) :
    ∃ (b : X _⦋0⦌) (e : ∀ i, Edge (a i) b),
      (pullback.fst (forgetAt (a 0)) (forgetAt (a 1))).app _ w = altSlice.ofEdge (e 0) ∧
        (pullback.snd (forgetAt (a 0)) (forgetAt (a 1))).app _ w = altSlice.ofEdge (e 1) := by
  obtain ⟨e₀, h₀⟩ := altSlice.exists_ofEdge_eq
    ((pullback.fst (forgetAt (a 0)) (forgetAt (a 1))).app _ w) rfl
  obtain ⟨e₁, h₁⟩ := altSlice.exists_ofEdge_eq
    ((pullback.snd (forgetAt (a 0)) (forgetAt (a 1))).app _ w) (snd_app_pullback w)
  exact ⟨_, Fin.cons e₀ (Fin.cons e₁ finZeroElim), h₀.symm, h₁.symm⟩

end DiscreteDiagram

/-- **Colimits in a full part.**  If a diagram in a full part of a quasicategory has a colimit whose
apex lies in that part, a cocone of the part is a colimit cocone there exactly when it is one in
the quasicategory. -/
theorem isColimitCocone_comp_fullSubcomplex_ι_iff [Quasicategory X] {K : SSet.{u}}
    {P : Set (X _⦋0⦌)} {h : K ⊗ Δ[1] ⟶ (fullSubcomplex X P : SSet.{u})}
    {x : (fullSubcomplex X P : SSet.{u}) _⦋0⦌} {c : K ⊗ Δ[1] ⟶ X} {y : X _⦋0⦌}
    (hc : IsColimitCocone c y) (hy : y ∈ P) (h₀ : ι₀ ≫ c = ι₀ ≫ h ≫ (fullSubcomplex X P).ι) :
    IsColimitCocone (h ≫ (fullSubcomplex X P).ι) x.1 ↔ IsColimitCocone h x := by
  refine ⟨isColimitCocone_of_comp_fullSubcomplex_ι h x, fun hh => ?_⟩
  have hP : ∀ b, c.app _ b ∈ P := by
    rintro ⟨k, t⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : K ⟶ X => φ.app _ k ∈ P) h₀).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 ((ι₀ ≫ h).app _ k).2)
    · refine (congrArg (fun φ : K ⟶ X => φ.app _ k ∈ P) hc.1).mpr ?_
      rwa [SSet.const_app_vertex]
  let c' : K ⊗ Δ[1] ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift c (range_le_fullSubcomplex c hP)
  have hc' : c' ≫ (fullSubcomplex X P).ι = c := Subcomplex.lift_ι _ _
  refine isColimitCocone_comp_of_eq _ (h := c') (a := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩)
    ((cancel_mono (fullSubcomplex X P).ι).1 ?_)
    (isColimitCocone_of_comp_fullSubcomplex_ι c' _ (hc'.symm ▸ hc)) (hc'.symm ▸ hc) hh
  rw [Category.assoc, hc', h₀, Category.assoc]

end InfinityCat
