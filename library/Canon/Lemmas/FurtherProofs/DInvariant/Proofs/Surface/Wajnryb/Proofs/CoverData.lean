import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Covering
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.ClassMoves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Stabiliser.Transitive

/-!
# The covering data

The twists generating the group of the first curve fix the class of that curve, the swap moves it
to the third curve and the mover carries the third to the fifth. So a map onto the mapping classes
is injective as soon as the group of the first curve maps injectively onto the stabiliser of the
class and the elements fixing both classes agree with the swap.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.curveGroup_smul_eq`
* `FurtherProofs.DInvariant.Surface.Wajnryb.Relations.injective_of_stabiliser`
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
  {Sg : ClosedOriented S g} {c : ℕ → Set S}
  {T : ℕ → HomeoMod Sg.orientation (∅ : Set S)}

/-- A conjugate fixes a class if the conjugated element fixes its preimage. -/
private theorem conj_smul_eq {M C : Type*} [Group M] [MulAction M C] {m t : M} {a b : C}
    (hm : m • b = a) (ht : t • b = b) : (m * t * m⁻¹) • a = a := by
  rw [mul_smul, mul_smul, ← hm, inv_smul_smul, ht]

/-- The group of the first curve fixes its class. -/
theorem curveGroup_smul_eq (hg : 3 ≤ g) (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (h0 : ∀ i, 1 ≤ i → i ≠ 4 → i ≤ 2 * g → Disjoint (c 0) (c i))
    (hT : ∀ i ≤ 2 * g, IsLeftDehnTwist Sg.orientation (c i) (T i))
    (h1 : IsSimpleClosedCurve (c 1)) {u : HomeoMod Sg.orientation (∅ : Set S)}
    (hu : u ∈ curveGroup g T) : u • CurveClass.mk (c 1) h1 = CurveClass.mk (c 1) h1 := by
  have hT' : ∀ i, 1 ≤ i → i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (T i) :=
    fun i _ hi => hT i hi
  have h := fun i (hi : 1 ≤ i) (hi' : i ≤ 2 * g) => isSimpleClosedCurve_chain hc hi hi'
  set a := CurveClass.mk (c 1) h1
  have hz : ∀ i (hi : 1 ≤ i) (hi' : i ≤ 2 * g), i ≠ 4 →
      T 0 • CurveClass.mk (c i) (h i hi hi') = CurveClass.mk (c i) (h i hi hi') :=
    fun i hi hi' h4 => (hT 0 (Nat.zero_le _)).smul_mk_of_disjoint _ (h0 i hi h4 hi')
  have hfar : ∀ i, 1 ≤ i → i ≤ 2 * g → i ≠ 2 → T i • a = a := fun i hi hi' h2 =>
    twist_smul_of_ne hc hT' hi hi' le_rfl (by omega) (by omega) h1
  have hflip : flipWord T • a = a := by
    simp only [flipWord, mul_smul]
    rw [twist_smul_twist_succ hc hT' (i := 1) le_rfl (by omega) h1 (h 2 (by omega) (by omega)),
      twist_succ_smul_twist hc hT' (i := 1) le_rfl (by omega) h1 (h 2 (by omega) (by omega))]
  suffices ∀ t ∈ insert (flipWord T) (keepSet g T), t • a = a from
    (Subgroup.closure_le (MulAction.stabilizer _ a)).2 (fun t ht => this t ht) hu
  rintro t (rfl | (rfl | rfl | rfl | rfl) | ⟨i, ⟨hi, hi'⟩, rfl⟩)
  · exact hflip
  · exact hfar 1 le_rfl (by omega) (by omega)
  · exact hz 1 le_rfl (by omega) (by omega)
  · refine conj_smul_eq (b := a) ?_ (hz 1 le_rfl (by omega) (by omega))
    have h3 := hfar 3 (by omega) (by omega) (by omega)
    have h4 := hfar 4 (by omega) (by omega) (by omega)
    rw [show otherMover T = T 4 * T 3 * flipWord T * T 3 * T 4 by
      simp [otherMover, flipWord, mul_assoc]]
    simp only [mul_smul, h4, h3, hflip]
  · refine conj_smul_eq (b := CurveClass.mk (c 5) (h 5 (by omega) (by omega))) ?_
      (hz 5 (by omega) (by omega) (by omega))
    have c13 : Commute (T 3) (T 1) := (hT 3 (by omega)).commute (hT 1 (by omega)) h1
      (disjoint_chain hc (by omega) (by omega) le_rfl (by omega) (by omega))
    have c35 : Commute (T 5) (T 3) := (hT 5 (by omega)).commute (hT 3 (by omega))
      (h 3 (by omega) (by omega))
      (disjoint_chain hc (by omega) (by omega) (by omega) (by omega) (by omega))
    rw [show shiftMover T = T 2 * T 1 * (T 3 * T 2) * (T 4 * T 3 * (T 5 * T 4)) by
      simp only [shiftMover, skipMover]
      rw [mul_assoc (T 2) (T 3), c13.eq, mul_assoc (T 4) (T 5), c35.eq]
      simp only [mul_assoc]]
    simp only [mul_smul]
    rw [twist_succ_smul_twist hc hT' (i := 4) (by omega) (by omega) (h 4 (by omega) (by omega))
        (h 5 (by omega) (by omega)),
      twist_succ_smul_twist hc hT' (i := 3) (by omega) (by omega) (h 3 (by omega) (by omega))
        (h 4 (by omega) (by omega)),
      twist_succ_smul_twist hc hT' (i := 2) (by omega) (by omega) (h 2 (by omega) (by omega))
        (h 3 (by omega) (by omega)),
      twist_succ_smul_twist hc hT' (i := 1) le_rfl (by omega) h1 (h 2 (by omega) (by omega))]
  · exact hfar i (by omega) hi' (by omega)

variable {G : Type*} [Group G] {x : ℕ → G}

/-- **The covering.** A map onto the mapping classes from a group with the relations is injective
if the group of the first curve maps injectively onto the stabiliser of that curve and the
elements fixing the first and the third agree with the swap. -/
theorem Relations.injective_of_stabiliser (R : Relations g x)
    (hgen : Subgroup.closure (Set.range fun i : Fin (2 * g + 1) => x i) = ⊤)
    (hg : 3 ≤ g) (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (h0 : ∀ i, 1 ≤ i → i ≠ 4 → i ≤ 2 * g → Disjoint (c 0) (c i))
    (φ : G →* HomeoMod Sg.orientation (∅ : Set S))
    (hT : ∀ i ≤ 2 * g, IsLeftDehnTwist Sg.orientation (c i) (φ (x i)))
    (hφ : Function.Surjective φ) (h1 : IsSimpleClosedCurve (c 1))
    (hinj : ∀ u ∈ curveGroup g x, φ u = 1 → u = 1)
    (hsurj : ∀ a, a • CurveClass.mk (c 1) h1 = CurveClass.mk (c 1) h1 →
      ∃ u ∈ curveGroup g x, φ u = a)
    (hpair : ∀ u ∈ curveGroup g x,
      φ u • φ (swapWord x) • CurveClass.mk (c 1) h1 = φ (swapWord x) • CurveClass.mk (c 1) h1 →
        (swapWord x)⁻¹ * u * swapWord x ∈ curveGroup g x) :
    Function.Injective φ := by
  have hT' : ∀ i, 1 ≤ i → i ≤ 2 * g → IsLeftDehnTwist Sg.orientation (c i) (φ (x i)) :=
    fun i _ hi => hT i hi
  have h3 := isSimpleClosedCurve_chain hc (i := 3) (by omega) (by omega)
  have h5 := isSimpleClosedCurve_chain hc (i := 5) (by omega) (by omega)
  have hqφ : φ (swapWord x) = swapWord fun i => φ (x i) := by simp [swapWord]
  have hq : φ (swapWord x) • CurveClass.mk (c 1) h1 = CurveClass.mk (c 3) h3 := by
    rw [hqφ]; exact swapWord_smul_one hc hT' (by omega) h1 h3
  have hw : φ (skipMover x) • CurveClass.mk (c 3) h3 = CurveClass.mk (c 5) h5 := by
    rw [show φ (skipMover x) = skipMover fun i => φ (x i) by simp [skipMover]]
    exact skipMover_smul_three hc hT' hg h3 h5
  have hfix : ∀ u ∈ curveGroup g x, φ u • CurveClass.mk (c 1) h1 = CurveClass.mk (c 1) h1 :=
    fun u hu => curveGroup_smul_eq hg hc h0 hT h1 (by
      have := Subgroup.mem_map_of_mem φ hu
      rwa [map_curveGroup] at this)
  refine R.injective_of_data hgen Sg hg hc φ
    { adj_smul := fun a _ _ h => CutSystem.adj_smul a h
      mem_smul := fun a s _ h => CutSystem.smul_mem_curves_smul a s h
      base_mem := mem_alternateSystem.2
        ⟨1, _, ⟨le_rfl, by omega, .inl ⟨by omega, 0, rfl⟩⟩, rfl⟩
      fixes := hfix
      eq_one := hinj
      surj := hsurj
      sq_mem := keepGroup_le_curveGroup R.swapWord_mul_self_mem
      w_mem := keepGroup_le_curveGroup (Relations.skipMover_mem hg)
      triangle := keepGroup_le_curveGroup R.triangle_mem
      pair := hpair
      exists_pair := fun _ _ _ ha hb hab =>
        exists_pair (Sg := Sg) (by omega) hc hφ h1 h3 hq ha hb hab
      exists_triple := fun _ _ _ _ ha hb hd hab had hbd =>
        exists_triple (Sg := Sg) hg hc hφ h1 h3 h5 hq hw ha hb hd hab had hbd
      swap_ne := fun e => chainClass_ne Sg (by omega) hc (i := 1) (k := 3) le_rfl (by omega)
        (by omega) (hq ▸ e).symm
      shared := fun _ _ h => CutSystem.exists_mem_of_adj (by omega) h } ?_ ?_ ?_
  · rw [hqφ]; exact swapWord_smul_system hc hT' (by omega)
  · rintro i hi (rfl | hodd)
    · exact twist_smul_system_of_disjoint hc (by omega) (hT 0 hi) fun j hj hj' =>
        h0 j (by rcases hj with ⟨r, rfl⟩; omega) (by rintro rfl; exact absurd hj (by decide)) hj'
    · exact twist_smul_system hc hT' (by omega) hi hodd
  · exact fun k hk hk' => twist_even_smul_system hc hT' (by omega) (by omega) hk'

end FurtherProofs.DInvariant.Surface.Wajnryb
