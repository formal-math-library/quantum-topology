import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths
import Canon.Lemmas.InfinityCat.Straightening.VerticalTransport

/-!
# Vertical equivalences of a coCartesian fibration

The vertical equivalences of a map are its vertical paths all whose components are coCartesian
edges, that is, for an inner fibration, invertible edges of the fibres.  For a coCartesian
fibration each of the two ends is a trivial fibration, and two ends of an edge of vertical
equivalences are coCartesian together.

## Main definitions and results

* `InfinityCat.Straightening.VerticalEquivalence`, with `ev`, `curry`, `source`, `target`, `refl`.
* `InfinityCat.Straightening.VerticalEquivalence.rlp_monomorphisms_source` and
  `rlp_monomorphisms_target`: the ends are trivial fibrations.
* `InfinityCat.Straightening.VerticalEquivalence.isCoCartesianEdge_source_iff`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.Straightening

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- The vertical paths with coCartesian components. -/
def verticalEquivalences : (VerticalPath p).Subcomplex where
  obj n := {h | ∀ k : (stdSimplex.obj n.unop : SSet.{u}) _⦋0⦌,
    IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h.1))}
  map {n m} φ h hh k := by
    have hk := hh ((stdSimplex.map φ.unop).app _ k)
    change IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ (stdSimplex.map φ.unop ▷ Δ[1]) ≫ h.1))
    rwa [lift_whiskerRight_assoc, SSet.const_comp]

/-- The simplicial set of vertical equivalences of a map. -/
abbrev VerticalEquivalence : SSet.{u} := (verticalEquivalences p : SSet.{u})

namespace VerticalEquivalence

/-- The evaluation of vertical equivalences. -/
noncomputable def ev : VerticalEquivalence p ⊗ Δ[1] ⟶ E :=
  ((verticalEquivalences p).ι ▷ Δ[1]) ≫ VerticalPath.ev p

/-- The projection of vertical equivalences to the base. -/
noncomputable def proj : VerticalEquivalence p ⟶ B :=
  (verticalEquivalences p).ι ≫ VerticalPath.proj p

/-- Evaluations of vertical equivalences lie over constant paths of the base. -/
@[reassoc]
theorem ev_comp : ev p ≫ p = fst _ _ ≫ proj p := by
  rw [ev, Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc]
  rfl

/-- Evaluating a map to vertical equivalences evaluates its vertical paths. -/
theorem whiskerRight_ev {Z : SSet.{u}} (z : Z ⟶ VerticalEquivalence p) :
    (z ▷ Δ[1]) ≫ ev p = ((z ≫ (verticalEquivalences p).ι) ▷ Δ[1]) ≫ VerticalPath.ev p :=
  rfl

/-- The components of a map to vertical equivalences are coCartesian. -/
theorem isCoCartesianEdge_component {Z : SSet.{u}} (z : Z ⟶ VerticalEquivalence p)
    (k : Z _⦋0⦌) :
    IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ (z ▷ Δ[1]) ≫ ev p)) := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  have h : lift (SSet.const pt) (𝟙 Δ[1]) ≫ (SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫ (z ▷ Δ[1]) ≫ ev p =
      lift (SSet.const k) (𝟙 Δ[1]) ≫ (z ▷ Δ[1]) ≫ ev p := by
    rw [lift_whiskerRight_assoc, SSet.const_comp]
    refine congrArg (fun x ↦ lift (SSet.const x) (𝟙 Δ[1]) ≫ (z ▷ Δ[1]) ≫ ev p) ?_
    exact (SSet.yonedaEquiv_comp (𝟙 _) (SSet.yonedaEquiv.symm k)).symm.trans
      (by rw [Category.id_comp, Equiv.apply_symm_apply])
  have e : (SSet.yonedaEquiv.symm k ▷ Δ[1]) ≫ (z ▷ Δ[1]) ≫ ev p = (z.app _ k).1.1 := by
    rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_comp, whiskerRight_ev,
      SSet.yonedaEquiv_symm_comp, VerticalPath.yonedaEquiv_symm_ev]
    rfl
  rw [← h, e]
  exact (z.app _ k).2 _

/-- The map classified by a family of vertical equivalences. -/
noncomputable def curry {Z : SSet.{u}} (Φ : Z ⊗ Δ[1] ⟶ E) {h : Z ⟶ B} (hΦ : Φ ≫ p = fst _ _ ≫ h)
    (hc : ∀ k : Z _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ))) :
    Z ⟶ VerticalEquivalence p :=
  Subcomplex.lift (VerticalPath.curry p Φ hΦ) (by
    rintro n _ ⟨z, rfl⟩ k
    change IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ (SSet.yonedaEquiv.symm z ▷ Δ[1]) ≫ Φ))
    rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hc _)

/-- Evaluating a classified family of vertical equivalences gives it back. -/
@[reassoc]
theorem whiskerRight_curry_ev {Z : SSet.{u}} (Φ : Z ⊗ Δ[1] ⟶ E) {h : Z ⟶ B}
    (hΦ : Φ ≫ p = fst _ _ ≫ h) (hc) : (curry p Φ hΦ hc ▷ Δ[1]) ≫ ev p = Φ := by
  rw [whiskerRight_ev, show curry p Φ hΦ hc ≫ (verticalEquivalences p).ι =
    VerticalPath.curry p Φ hΦ from rfl, VerticalPath.whiskerRight_curry_ev]

/-- Maps into vertical equivalences are determined by their evaluations. -/
theorem hom_ext {Z : SSet.{u}} {z z' : Z ⟶ VerticalEquivalence p}
    (h : (z ▷ Δ[1]) ≫ ev p = (z' ▷ Δ[1]) ≫ ev p) : z = z' := by
  rw [← cancel_mono (verticalEquivalences p).ι]
  exact VerticalPath.hom_ext p (by rw [← whiskerRight_ev, ← whiskerRight_ev, h])

/-- The source of a vertical equivalence. -/
noncomputable def source : VerticalEquivalence p ⟶ E := ι₀ ≫ ev p

/-- The target of a vertical equivalence. -/
noncomputable def target : VerticalEquivalence p ⟶ E := ι₁ ≫ ev p

@[reassoc (attr := simp)]
theorem source_comp : source p ≫ p = proj p := by
  rw [source, Category.assoc, ev_comp, ι₀_fst_assoc]

@[reassoc (attr := simp)]
theorem target_comp : target p ≫ p = proj p := by
  rw [target, Category.assoc, ev_comp, ι₁_fst_assoc]

/-- The source of a map to vertical equivalences. -/
@[reassoc]
theorem comp_source {Z : SSet.{u}} (z : Z ⟶ VerticalEquivalence p) :
    z ≫ source p = ι₀ ≫ (z ▷ Δ[1]) ≫ ev p := by
  rw [source, ← Category.assoc, ← ι₀_comp, Category.assoc]

/-- The target of a map to vertical equivalences. -/
@[reassoc]
theorem comp_target {Z : SSet.{u}} (z : Z ⟶ VerticalEquivalence p) :
    z ≫ target p = ι₁ ≫ (z ▷ Δ[1]) ≫ ev p := by
  rw [target, ← Category.assoc, ← ι₁_comp, Category.assoc]

variable {p}

/-- A family of vertical equivalences relative to a monomorphism extends from either end: the
source of vertical equivalences of a coCartesian fibration is a trivial fibration. -/
theorem rlp_monomorphisms_source (hp : IsCoCartesianFibration p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (source p) := by
  rintro M N i (_ : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have htop : top ≫ proj p = i ≫ bot ≫ p := by
    rw [← source_comp, ← Category.assoc, sq.w, Category.assoc]
  obtain ⟨G, hG, hGi, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy_of_mono i bot
    (fst _ _ ≫ bot ≫ p) ((top ▷ Δ[1]) ≫ ev p) (by rw [ι₀_fst_assoc])
    (by rw [Category.assoc, ev_comp, whiskerRight_fst_assoc, htop, whiskerRight_fst_assoc])
    (by rw [← comp_source, sq.w]) (isCoCartesianEdge_component p top)
  refine ⟨⟨⟨curry p G hG hGc, hom_ext p ?_, ?_⟩⟩⟩
  · rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hGi]
  · rw [comp_source, whiskerRight_curry_ev, hG₀]

/-- The target of vertical equivalences of a coCartesian fibration is a trivial fibration. -/
theorem rlp_monomorphisms_target (hp : IsCoCartesianFibration p) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (target p) := by
  rintro M N i (_ : Mono i)
  refine ⟨fun {top bot} sq ↦ ?_⟩
  have htop : top ≫ proj p = i ≫ bot ≫ p := by
    rw [← target_comp, ← Category.assoc, sq.w, Category.assoc]
  obtain ⟨G, hG, hGi, hG₁, hGc⟩ := exists_vertical_homotopy_one_of_mono hp i bot
    ((top ▷ Δ[1]) ≫ ev p)
    (by rw [Category.assoc, ev_comp, whiskerRight_fst_assoc, htop])
    (by rw [← comp_target, sq.w]) (isCoCartesianEdge_component p top)
  refine ⟨⟨⟨curry p G hG hGc, hom_ext p ?_, ?_⟩⟩⟩
  · rw [comp_whiskerRight_assoc, whiskerRight_curry_ev, hGi]
  · rw [comp_target, whiskerRight_curry_ev, hG₁]

/-- The source of an edge of vertical equivalences is coCartesian exactly when its target is. -/
theorem isCoCartesianEdge_source_iff (hp : IsCoCartesianFibration p)
    (e : (VerticalEquivalence p) _⦋1⦌) :
    IsCoCartesianEdge p ((source p).app _ e) ↔ IsCoCartesianEdge p ((target p).app _ e) :=
  isCoCartesianEdge_iff_of_verticalHomotopy hp (ev p) (proj p) (ev_comp p)
    (fun k ↦ by simpa using isCoCartesianEdge_component p (𝟙 _) k) e

/-- The constant vertical equivalences of a coCartesian fibration. -/
noncomputable def refl (hp : IsCoCartesianFibration p) : E ⟶ VerticalEquivalence p :=
  curry p (fst E Δ[1]) rfl fun k ↦ by
    rw [lift_fst]
    have e : SSet.yonedaEquiv (SSet.const k : Δ[1] ⟶ E) = E.σ 0 k := by
      change E.map _ k = E.map _ k
      rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
    rw [e]
    exact isCoCartesianEdge_degenerateEdge hp k

@[reassoc (attr := simp)]
theorem refl_source (hp : IsCoCartesianFibration p) : refl hp ≫ source p = 𝟙 E := by
  rw [comp_source, refl, whiskerRight_curry_ev, ι₀_fst]

@[reassoc (attr := simp)]
theorem refl_target (hp : IsCoCartesianFibration p) : refl hp ≫ target p = 𝟙 E := by
  rw [comp_target, refl, whiskerRight_curry_ev, ι₁_fst]

end VerticalEquivalence

end InfinityCat.Straightening
