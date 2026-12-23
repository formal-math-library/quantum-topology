/-
Non-empty links of the plane in the skein of the crossing and curl relations.
-/
import Canon.Lemmas.Homfly.AxisStrands
import Canon.Lemmas.Homfly.CrossingCurlPlane
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Span
import Canon.Lemmas.Skein.OrientedBall

/-!
# The plane by the crossing and curl relations alone

Every non-empty link of the plane is a power of `x v⁻¹` times a closed braid with a strand, and
for invertible `z` every closed braid with a strand is a multiple of the closed straight strand.
Hence the empty link and one circle span the skein of the plane, and the relation of the circle
alone is all that separates it from `Homfly.ClosedSkein`.

## Main results

* `Homfly.CrossingCurlSkein.exists_closedBraid`: the closed braid of a non-empty link.
* `Homfly.CrossingCurlSkein.exists_mk_eq_smul_strand`: it is a multiple of one strand.
* `Homfly.CrossingCurlSkein.ker_toClosedSkein_univ`: the one further relation.
-/

noncomputable section

namespace Homfly.CrossingCurlSkein

open Set AnnulusLoop
open Braid (BraidGroup)

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R)

/-- A function of braids with the crossing relation in every place extends to a linear map on
the skein algebra. -/
theorem exists_linearMap_skeinAlgebra {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (τ : BraidGroup n → M)
    (hτ : ∀ i g h, (↑x⁻¹ : R) • τ (g * BraidGroup.σ i * h) -
      (x : R) • τ (g * (BraidGroup.σ i)⁻¹ * h) = z • τ (g * h)) :
    ∃ f : SkeinAlgebra R (↑x⁻¹ : R) z n →ₗ[R] M,
      ∀ g, f (SkeinAlgebra.ofBraid _ _ g) = τ g := by
  -- the functions with the relation carry the right translations
  let V : Submodule R (BraidGroup n → M) :=
    { carrier := {φ | ∀ i g h, (↑x⁻¹ : R) • φ (g * BraidGroup.σ i * h) -
        (x : R) • φ (g * (BraidGroup.σ i)⁻¹ * h) = z • φ (g * h)}
      zero_mem' := fun i g h => by simp
      add_mem' := fun {a b} ha hb i g h => by
        simp only [Pi.add_apply, smul_add, ← ha i g h, ← hb i g h]
        abel
      smul_mem' := fun c a ha i g h => by
        simp only [Pi.smul_apply, smul_comm _ c, ← smul_sub, ha i g h] }
  let ρ : BraidGroup n →* Module.End R V :=
    { toFun := fun k =>
        { toFun := fun φ => ⟨fun a => φ.1 (a * k), fun i g h => by
            simpa only [mul_assoc] using φ.2 i g (h * k)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun a => by
        show φ.1 (a * 1) = φ.1 a
        rw [mul_one])
      map_mul' := fun k l => LinearMap.ext fun φ => Subtype.ext (funext fun a => by
        show φ.1 (a * (k * l)) = φ.1 (a * k * l)
        rw [mul_assoc]) }
  let P : MonoidAlgebra R (BraidGroup n) →ₐ[R] Module.End R V := MonoidAlgebra.lift R _ _ ρ
  have hP : ∀ ⦃a b⦄, skeinRel R (↑x⁻¹ : R) z n a b → P a = P b := by
    rintro a b ⟨i, rfl, rfl⟩
    simp only [Ring.inverse_unit, inv_inv, map_sub, map_smul, P, MonoidAlgebra.lift_of, map_one]
    refine LinearMap.ext fun φ => Subtype.ext (funext fun a => ?_)
    have h := φ.2 i a 1
    simp only [mul_one] at h
    exact h
  let L : SkeinAlgebra R (↑x⁻¹ : R) z n →ₐ[R] Module.End R V := RingQuot.liftAlgHom R ⟨P, hP⟩
  refine ⟨
    { toFun := fun u => (L u ⟨τ, hτ⟩).1 1
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }, fun g => ?_⟩
  have e : L (SkeinAlgebra.ofBraid _ _ g) = ρ g :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R P hP _).trans (MonoidAlgebra.lift_of _ _)
  show (L (SkeinAlgebra.ofBraid _ _ g) ⟨τ, hτ⟩).1 1 = τ g
  rw [e]
  show τ (1 * g) = τ g
  rw [one_mul]

/-- The crossing relation at a place of a closed braid. -/
theorem proj_braidClass_crossing {n : ℕ} (i : Fin (n - 1)) (g h : BraidGroup n) :
    (↑x⁻¹ : R) • proj univ x v z (Finsupp.single (braidClass mem_interior_univ
          (g * BraidGroup.σ i * h)) 1) -
        (x : R) • proj univ x v z (Finsupp.single (braidClass mem_interior_univ
          (g * (BraidGroup.σ i)⁻¹ * h)) 1) =
      z • proj univ x v z (Finsupp.single (braidClass mem_interior_univ (g * h)) 1) := by
  obtain ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, ep, em, ez⟩ :=
    exists_crossing_triple (F := univ) (hF := mem_interior_univ) i (h * g)
  have hc : ∀ a : BraidGroup n, braidClass (F := univ) mem_interior_univ (g * a * h) =
      braidClass mem_interior_univ (a * (h * g)) := fun a => by
    rw [mul_assoc, braidClass_mul_comm, mul_assoc]
  have h1 := hc 1
  rw [mul_one, one_mul] at h1
  rw [hc, hc, h1, ← ep, ← em, ← ez, ← sub_eq_zero]
  simp only [← map_smul, ← map_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact proj_eq_zero_iff.2 (Submodule.subset_span
    (Or.inl ⟨φ, Tp, Tm, Tz, hφ, hp, hm, hz, hpm, hpz, rfl⟩))

/-- For invertible `z` a closed braid with a strand is a multiple of the closed straight
strand. -/
theorem proj_braidClass_mem_span {z' : R} (hz : z' * z = 1) {n : ℕ} (hn : 0 < n)
    (β : BraidGroup n) :
    proj univ x v z (Finsupp.single (braidClass mem_interior_univ β) 1) ∈ Submodule.span R
      {proj univ x v z (Finsupp.single
        (braidClass mem_interior_univ (1 : BraidGroup 1)) 1)} := by
  set W := Submodule.span R
    {proj univ x v z (Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 1)) 1)}
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨τ, hτ⟩ := exists_linearMap_skeinAlgebra x z
      (fun g : BraidGroup (m + 1) =>
        proj univ x v z (Finsupp.single (braidClass mem_interior_univ g) 1))
      (proj_braidClass_crossing x v z)
    -- a cycle beside a braid on fewer strands
    have block : ∀ p, p ≤ m → ∀ g : BraidGroup p, ∀ q, p ≤ q → q ≤ m → ∀ hq : p ≤ q + 1,
        proj univ x v z (Finsupp.single (braidClass mem_interior_univ
          (SkeinAlgebra.castBraid hq g * SkeinAlgebra.cycleBraid q p)) 1) ∈ W := by
      intro p hp g q hpq
      induction q, hpq using Nat.le_induction with
      | base =>
        intro _ hq
        have e : SkeinAlgebra.cycleBraid p p = 1 := by
          rw [SkeinAlgebra.cycleBraid, List.drop_of_length_le (by simp), List.map_nil,
            List.prod_nil]
        rw [e, mul_one, castBraid_succ]
        rcases Nat.eq_zero_or_pos p with rfl | hp0
        · obtain ⟨w, rfl⟩ := exists_word g
          rcases w with _ | ⟨⟨i, -⟩, -⟩
          · rw [show FreeGroup.mk ([] : List (Fin (0 - 1) × Bool)) = 1 from rfl, map_one, map_one]
            exact Submodule.mem_span_singleton_self _
          · exact i.elim0
        · have h := Submodule.smul_mem W (((↑v⁻¹ : R) - v)) (ih p (by omega) hp0 g)
          rw [← smul_proj_inclSucc x v z hp0 g] at h
          simpa [smul_smul, hz] using Submodule.smul_mem W z' h
      | succ q hpq' hstep =>
        intro hqm hq
        have h := proj_stabilised x v z
          (SkeinAlgebra.castBraid (hpq'.trans (Nat.le_succ q)) g * SkeinAlgebra.cycleBraid q p)
          (Fin.last q : Fin (q + 2 - 1)) rfl true
        rw [cycleBraid_succ hpq', inclSucc_castBraid (hpq'.trans (Nat.le_succ q)) hq, ← mul_assoc,
          ← map_mul]
        simp only [if_true] at h
        rw [h]
        exact Submodule.smul_mem W _ (hstep (by omega) _)
    have key := HeckeAlgebraB.Induced.traceMap_mem_of_cw
      (τ.comp (SkeinAlgebra.ofHecke x z (m + 1)).toLinearMap)
      (fun u w => by
        let S := SkeinAlgebra R (↑x⁻¹ : R) z (m + 1)
        have h : ∀ a b : S, τ (a * b) = τ (b * a) := fun a b => by
          have e : ∀ g : BraidGroup (m + 1),
              τ.comp (LinearMap.mulRight R (SkeinAlgebra.ofBraid _ _ g)) =
                τ.comp (LinearMap.mulLeft R (SkeinAlgebra.ofBraid _ _ g)) := fun g =>
            SkeinAlgebra.linearMap_ext x z fun k => by
              simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
                ← map_mul, hτ, braidClass_mul_comm]
          have e' : τ.comp (LinearMap.mulLeft R a) = τ.comp (LinearMap.mulRight R a) :=
            SkeinAlgebra.linearMap_ext x z fun g => by
              simpa using LinearMap.congr_fun (e g) a
          simpa using LinearMap.congr_fun e' b
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, h])
      W (fun p hp y => by
        rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, SkeinAlgebra.ofHecke_incl,
          SkeinAlgebra.ofHecke_cw]
        refine mem_of_forall_braid x z τ (hp.trans (Nat.le_succ m)) _ (fun g => ?_) _
        rw [hτ]
        exact block p hp g m hp le_rfl _)
    obtain ⟨u, hu⟩ := SkeinAlgebra.ofHecke_surjective x z (m + 1)
      (SkeinAlgebra.ofBraid _ _ β)
    rw [← hτ β, ← hu]
    exact key u

/-- A non-empty link of the plane is a power of `x v⁻¹` times a closed braid with a strand. -/
theorem exists_closedBraid (L : ClosedLink (univ : Set ℂ)) (hL : L.1.points ≠ ∅) :
    ∃ (n : ℕ) (β : BraidGroup n) (e : ℤ), 0 < n ∧ mk x v z L =
      (((x * v⁻¹) ^ e : Rˣ) : R) •
        proj univ x v z (Finsupp.single (braidClass mem_interior_univ β) 1) := by
  obtain ⟨m, K, hK⟩ := exists_ofFramedLink_eq L
  obtain ⟨κ, hκ, hbr⟩ := K.toLink.exists_isotopic_braided
  obtain ⟨n, β, w, L₀, -, ⟨f, hf⟩, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
  have hm : m ≠ 0 := by
    rintro rfl
    have hK0 : (ofFramedLink K).1.points = ∅ := (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩
    have h : emptyCoefficient (R := ℤ) univ 1 1 0 (mk 1 1 0 L) =
        emptyCoefficient (R := ℤ) univ 1 1 0 (mk 1 1 0 (ofFramedLink K)) :=
      congrArg _ (mk_congr hK)
    rw [emptyCoefficient_mk, emptyCoefficient_mk, if_neg hL, if_pos hK0] at h
    exact zero_ne_one h
  have hb : Braid.IsBraided L₀ := Braid.IsClosedBraid.isBraided ⟨f, hf⟩
  obtain ⟨K', hK', hiso'⟩ := K.exists_isotopic_of_link_isotopic (hκ.trans hiso.symm)
  obtain ⟨k, hk⟩ := K'.exists_isotopic_twist (Braid.upright L₀ hb) fun i t => by
    rw [hK']
    rfl
  obtain ⟨J, hJ, hJ'⟩ := exists_mk_ofFramedLink_twist_eq hf hb k
  refine ⟨n, BraidGroup.mk n (FreeGroup.mk w), ∑ c, k c, (f ⟨0, by omega⟩).pos, ?_⟩
  have e : mk x v z L = proj univ x v z (Finsupp.single (Quot.mk _ L) 1) := rfl
  rw [e, hK, mk_ofFramedLink_eq_of_isotopicB (hiso'.trans hk), hJ', proj_turnedClass, hJ,
    braidClass_mk]
  rfl

/-- For invertible `z` a non-empty link of the plane is a multiple of the closed straight
strand, by the two relations alone. -/
theorem exists_mk_eq_smul_strand (hz : IsUnit z) (L : ClosedLink (univ : Set ℂ))
    (hL : L.1.points ≠ ∅) :
    ∃ c : R, mk x v z L =
      c • proj univ x v z (Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 1)) 1) := by
  obtain ⟨n, β, e, hn, h⟩ := exists_closedBraid x v z L hL
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (proj_braidClass_mem_span x v z hz.val_inv_mul hn β)
  exact ⟨(((x * v⁻¹) ^ e : Rˣ) : R) * c, by rw [h, ← hc, smul_smul]⟩

/-- The closed straight strand is `(v⁻¹ - v) / z` times the empty link once the relations of the
circles are imposed. -/
theorem smul_toClosedSkein_strand :
    z • toClosedSkein univ x v z (proj univ x v z
        (Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 1)) 1)) =
      ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  have h := smul_proj_braidClass_inclSucc x v z (1 : BraidGroup 0)
  rw [map_one, Homfly.proj_braidClass_zero] at h
  exact h

/-- The flat circle alone is `(v⁻¹ - v) / z` times the empty link in `Homfly.ClosedSkein`. -/
theorem smul_closedSkein_circle :
    z • ClosedSkein.mk x v z
        (⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩ : ClosedLink univ) =
      ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  let O : ClosedLink (univ : Set ℂ) := ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩
  have he : (ClosedLink.empty (univ : Set ℂ)).1.points = ∅ :=
    (AxisStrands.points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  have hc : O.1.points = trivialCircle := PlaneCircle.points_circle
  have hball : ∀ q ∈ trivialCircle, q.1 ∈ Skein.standardBall := by
    rintro q ⟨t, -, a, e, b, -, -, rfl⟩ k
    show |Knot.unknotCurve t k| ≤ 3
    fin_cases k <;> simp [Knot.unknotCurve] <;>
      linarith [Real.abs_cos_le_one t, Real.abs_sin_le_one t]
  have hmem : Finsupp.single (Quot.mk _ (ClosedLink.empty univ)) ((↑v⁻¹ : R) - v) -
      Finsupp.single (Quot.mk _ O) z ∈ circleRelators (univ : Set ℂ) v z := by
    refine ⟨id, _, _, ⟨Skein.isOrientedBall_id, fun p _ => by simp [thickening]⟩, ?_, ?_, ?_, rfl⟩
    · show _ ∩ _ = _
      rw [he]
      simp
    · show _ ∩ _ = _
      rw [hc]
      simp
    · show _ \ _ = _ \ _
      rw [he, hc]
      ext q
      simpa using hball q
  symm
  rw [← sub_eq_zero]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
  simpa [Finsupp.smul_single] using hmem

/-- For invertible `z` one relation separates the skein of the plane from `Homfly.ClosedSkein`:
the value of the circle alone. -/
theorem ker_toClosedSkein_univ (hz : IsUnit z) :
    LinearMap.ker (toClosedSkein univ x v z) = Submodule.span R
      {((↑v⁻¹ : R) - v) • mk x v z (ClosedLink.empty univ) - z • proj univ x v z
        (Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 1)) 1)} := by
  set O := proj univ x v z (Finsupp.single (braidClass mem_interior_univ (1 : BraidGroup 1)) 1)
  set E := mk x v z (ClosedLink.empty (univ : Set ℂ))
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · have hspan : ∀ a, ∃ r s : R, a = r • E + s • O := fun a => by
      induction a using induction_mk with
      | zero => exact ⟨0, 0, by simp⟩
      | add a b ha hb =>
        obtain ⟨r, s, rfl⟩ := ha
        obtain ⟨r', s', rfl⟩ := hb
        exact ⟨r + r', s + s', by simp only [add_smul]; abel⟩
      | smul t D =>
        by_cases hD : D.1.points = ∅
        · have hDE : D = ClosedLink.empty univ := by
            obtain ⟨⟨a, b, A, B⟩, hA⟩ := D
            obtain ⟨rfl, rfl⟩ := (AxisStrands.points_eq_empty_iff _).1 hD
            exact Subtype.ext (by simp [ClosedLink.empty, Subsingleton.elim A Fin.elim0,
              Subsingleton.elim B Fin.elim0])
          exact ⟨t, 0, by rw [hDE, zero_smul, add_zero]⟩
        · obtain ⟨c, hc⟩ := exists_mk_eq_smul_strand x v z hz D hD
          exact ⟨0, t * c, by rw [hc, smul_smul, zero_smul, zero_add]⟩
    obtain ⟨r, s, rfl⟩ := hspan a
    have hO : toClosedSkein univ x v z O =
        ((↑hz.unit⁻¹ : R) * ((↑v⁻¹ : R) - v)) • ClosedSkein.mk x v z (ClosedLink.empty univ) := by
      rw [mul_smul, ← smul_toClosedSkein_strand, smul_smul, hz.val_inv_mul, one_smul]
    have hr := congrArg (planeValue x v hz) (LinearMap.mem_ker.1 ha)
    rw [map_add, map_smul, map_smul, hO, toClosedSkein_mk, map_zero, map_add, map_smul, map_smul,
      map_smul, planeValue_empty] at hr
    simp only [smul_eq_mul, mul_one] at hr
    refine Submodule.mem_span_singleton.2 ⟨-(s * ↑hz.unit⁻¹), ?_⟩
    rw [smul_sub, smul_smul, smul_smul, neg_mul _ z, mul_assoc s, hz.val_inv_mul, mul_one,
      neg_smul s, sub_neg_eq_add, eq_neg_of_add_eq_zero_left hr]
    congr 2
    ring
  · rintro _ rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, toClosedSkein_mk,
      smul_toClosedSkein_strand, sub_self]

end Homfly.CrossingCurlSkein
