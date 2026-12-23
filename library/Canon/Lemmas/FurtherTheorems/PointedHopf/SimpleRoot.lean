/-
Simple roots of data of finite Cartan type: root vectors and values.
-/
import Canon.Lemmas.FurtherTheory.DeConciniKacLCenter
import Canon.Lemmas.FurtherTheorems.PointedHopf.RootValue
import Canon.Lemmas.FurtherTheorems.PointedHopf.ValueIdeal

/-!
# Simple roots

The root vector of a simple root `α_i` of a datum of finite Cartan type is `x_i`, and its value is
`u_i = μ_i (1 - g_i ^ N_i)`, where `N_i` is the order of `χ_i(g_i)`.
-/

noncomputable section

open FreeAlgebra QuantumGroup
open GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}

namespace FiniteCartanDatum

/-- The group element of a simple root. -/
theorem groupAt_single (i : Fin θ) : D.groupAt (Finsupp.single i 1) = D.g i := by
  rw [groupAt, Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
    (by simp), Finsupp.single_eq_same, zpow_one]

/-- The character of a simple root. -/
theorem characterAt_single (i : Fin θ) : D.characterAt (Finsupp.single i 1) = D.χ i := by
  refine MonoidHom.ext fun a => ?_
  rw [characterAt, MonoidHom.finsetProd_apply, Finset.prod_eq_single i
    (fun j _ hj => by simp [MonoidHom.zpow_apply, Finsupp.single_eq_of_ne hj]) (by simp),
    MonoidHom.zpow_apply, Finsupp.single_eq_same, zpow_one]

variable [h : D.HasOddOrders] {w : List (Fin θ)} {r : Fin w.length} {i : Fin θ}
  (hi : D.wordRoot w r = Finsupp.single i 1)
include hi

/-- At a simple root `α_i` the exponent `N_β` is the order of `χ_i(g_i)`. -/
theorem rootOrder_of_simple : D.rootOrder w r = orderOf (D.χ i (D.g i)) :=
  D.isOddCartanType.orderOf_eq (component_of_wordRoot_ne_zero (by simp [hi])).symm

/-- At a simple root `α_i` the group element is `g_i ^ N_i`. -/
theorem powerGroup_of_simple : D.powerGroup w r = D.g i ^ orderOf (D.χ i (D.g i)) := by
  rw [powerGroup, hi, groupAt_single, rootOrder_of_simple hi]

/-- The generator `x_i` of the free algebra gives the root vector of `α_i`. -/
theorem isRootVector_ι [CharZero k] (hw : D.IsLongestWord w) : D.IsRootVector w r (ι k i) := by
  have hc := D.isOddCartanType
  obtain ⟨ζ, ho, hj⟩ := hc.exists_root (w.get r)
  let p := fun j => component D.toCartanDatum j = component D.toCartanDatum (w.get r)
  have hp : ∀ i j, p i → ¬p j → D.cartan i j = 0 := cartan_eq_zero_of_component
  have hodd : Odd (orderOf ζ) := ho ▸ h.odd (w.get r)
  have hζ (j) (hj' : D.component j = D.component (w.get r)) : D.χ j (D.g j) = ζ ^ (2 * D.d j) :=
    hj j (component_eq_component_iff.2 hj')
  have hpi : p i := component_of_wordRoot_ne_zero (r := r) (by simp [hi])
  have hi' : (restrictCartan D.toCartanDatum p).wordRoot (subword p w) (subPos r rfl) =
      Finsupp.single ⟨i, hpi⟩ 1 :=
    Finsupp.mapDomain_injective Subtype.val_injective (by
      rw [← wordRoot_eq_mapDomain hp r rfl, hi, Finsupp.mapDomain_single])
  refine ⟨?_, ζ, hodd, hζ, (hc.eq_posRootVector_iff hw r hodd hζ).1 ?_⟩
  · rw [hi, Finsupp.single_eq_pi_single]
    exact ι_mem_freePiece i
  · have e := (toSpec_incl_eq_posRootVector_iff hp ζ (ι k ⟨i, hpi⟩) r rfl).2 ((toSpec_ι _).trans
      (FurtherTheory.DeConciniKacLCenter.rootVectors_eq_of_simple
        (isFiniteType_restrictCartan D.toCartanDatum p D.isSemisimple.1) (hc.isGoodValue hodd hζ)
        (isLongestWord_subword hp hw).1 _ hi').1.symm)
    rwa [incl_ι, ← twist_ι (D.cocycle ζ)] at e

end FiniteCartanDatum

variable [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w) {r : Fin w.length}
  {i : Fin θ}
  (hi : D.wordRoot w r = Finsupp.single i 1)
include hi

/-- The root vector of a simple root `α_i` is `x_i`. -/
theorem rootVector_of_simple [IsAlgClosed k] [CharZero k] :
    rootVector h3 lam hw r = LinkedHopfAlgebra.x lam i :=
  ((FiniteCartanDatum.isRootVector_ι hi hw).lift_eq_rootVector h3 lam hw).symm.trans
    (lift_ι_apply _ _)

/-- The value of a simple root `α_i` is `μ_i (1 - g_i ^ N_i)`. -/
theorem IsRootValue.eq_of_simple {μ : Fin w.length → k} {u : Fin w.length → MonoidAlgebra k Γ}
    (hu : IsRootValue h3 lam hw μ u) :
    u r = μ r • (1 - MonoidAlgebra.of k Γ (D.g i ^ orderOf (D.χ i (D.g i)))) := by
  obtain ⟨t, ht, -, e⟩ := hu r
  have h1 : wordHeight D w r = 1 := by
    have h2 := cast_wordHeight hw (r := r)
    rw [hi, Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_eq_of_ne hj])
      (by simp), Finsupp.single_eq_same] at h2
    exact_mod_cast h2
  obtain rfl : t = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (ht p hp).2.1
    have h2 := wordHeight_lt hw (ht p hp).1 (ht p hp).2.2 hs
    have h3 := wordHeight_pos hw s
    omega)
  rw [e, Finsupp.sum_zero_index, add_zero, FiniteCartanDatum.powerGroup_of_simple hi]

end FurtherTheorems.PointedHopf

end
