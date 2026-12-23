import Canon.Lemmas.Links2.PuncturedPlane.Circles
import Canon.Lemmas.Surface.BirmanHilden.Cover
import Canon.Published2.GeometricBasis

/-!
# Free bases of the marked sphere and geometric bases of the punctured plane

The proof of the theorem of Birman and Hilden takes the points `0, …, n - 1` and `∞` out of the
sphere. It calls an isomorphism of the fundamental group with a free group a free basis if loops
round the removed points go to the generators and to the inverse of their product, up to
conjugation. The official notion of a geometric basis is about elements of the fundamental group of
the plane without `0, …, n - 1`. The two agree: the elements that a free basis carries to the
generators are a geometric basis, and every geometric basis arises so.

## Main definitions

* `Published2.Links.PuncturedPlane.toSphere n`: the plane without `0, …, n - 1` as the sphere
  without these points and `∞`.

## Main results

* `Published2.Links.PuncturedPlane.isFreeBasis_iff`: the comparison.
-/

noncomputable section

open Braid.SphereMotion Braid.Straighten Complex FundamentalGroup Metric Surface.BirmanHilden

namespace Published2.Links.PuncturedPlane

open Published2.PuncturedPlane

section Circles

variable {V : Set ℂ}

/-- The circle `z ↦ z₀ + z * w` in the plane without the punctures. -/
def circleMap (z₀ w : ℂ) (h : ∀ z : Circle, z₀ + z * w ∉ V) : C(Circle, ↥Vᶜ) :=
  ⟨fun z => ⟨z₀ + z * w, h z⟩, by fun_prop⟩

/-- A circle that encloses all punctures contains none. -/
theorem notMem_of_subset_ball {z₀ w : ℂ} (h : V ⊆ ball z₀ ‖w‖) (z : Circle) : z₀ + z * w ∉ V :=
  fun hv => by simpa [Circle.norm_coe] using h hv

/-- A circle that encloses no puncture but its centre contains none. -/
theorem notMem_of_inter_eq {v w : ℂ} (h : closedBall v ‖w‖ ∩ V = {v}) (hw : w ≠ 0) (z : Circle) :
    v + z * w ∉ V :=
  notMem_of_dist_le h (by simp [Circle.norm_coe]) (by simpa using hw)

/-- Two circles that enclose all punctures are freely homotopic. -/
theorem homotopic_of_subset_ball {z₀ z₁ w₀ w₁ : ℂ} (h₀ : V ⊆ ball z₀ ‖w₀‖) (h₁ : V ⊆ ball z₁ ‖w₁‖)
    {γ₀ γ₁ : C(Circle, ↥Vᶜ)} (hγ₀ : ∀ z, (γ₀ z : ℂ) = z₀ + z * w₀)
    (hγ₁ : ∀ z, (γ₁ z : ℂ) = z₁ + z * w₁) : γ₀.Homotopic γ₁ := by
  let m : ℝ → ℂ := fun s => (1 - s) • z₀ + s • z₁
  let ρ : ℝ → ℝ := fun s => (1 - s) * ‖w₀‖ + s * ‖w₁‖
  let w : ℝ → ℂ := fun s => ρ s * exp (((1 - s) * w₀.arg + s * w₁.arg : ℝ) * I)
  have hV : ∀ (s : unitInterval) (z : Circle), m s + z * w s ∈ Vᶜ := fun s z hv => by
    have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
    have hs' : 0 ≤ (s : ℝ) := s.2.1
    have h1 : ‖(z : ℂ) * w s‖ = ρ s := by
      rw [norm_mul, Circle.norm_coe, one_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h2 : ‖(z : ℂ) * w s‖ ≤
        (1 - (s : ℝ)) * ‖m s + z * w s - z₀‖ + s * ‖m s + z * w s - z₁‖ := by
      conv_lhs => rw [show (z : ℂ) * w s =
        (1 - (s : ℝ)) • (m s + z * w s - z₀) + (s : ℝ) • (m s + z * w s - z₁) by
          simp only [m, real_smul]; push_cast; ring]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg hs']
    rw [h1] at h2
    have h3 := mem_ball_iff_norm.1 (h₀ hv)
    have h4 := mem_ball_iff_norm.1 (h₁ hv)
    rcases hs.eq_or_lt with h | h <;> nlinarith
  refine ⟨{ toFun := fun p => ⟨m p.1 + p.2 * w p.1, hV _ _⟩
            continuous_toFun := by fun_prop
            map_zero_left := fun z => Subtype.ext ?_
            map_one_left := fun z => Subtype.ext ?_ }⟩
  · simp [m, w, ρ, hγ₀]
  · simp [m, w, ρ, hγ₁]

/-- Two circles about one puncture that enclose no other puncture are freely homotopic. -/
theorem homotopic_of_inter_eq {v w₀ w₁ : ℂ} (h₀ : closedBall v ‖w₀‖ ∩ V = {v})
    (h₁ : closedBall v ‖w₁‖ ∩ V = {v}) {γ₀ γ₁ : C(Circle, ↥Vᶜ)}
    (hγ₀ : ∀ z, (γ₀ z : ℂ) = v + z * w₀) (hγ₁ : ∀ z, (γ₁ z : ℂ) = v + z * w₁) :
    γ₀.Homotopic γ₁ := by
  have hv : v ∈ V := (h₀.symm ▸ Set.mem_singleton v : v ∈ closedBall v ‖w₀‖ ∩ V).2
  have hw₀ : w₀ ≠ 0 := fun h => (γ₀ 1).2 (by rwa [hγ₀, h, mul_zero, add_zero])
  have hw₁ : w₁ ≠ 0 := fun h => (γ₁ 1).2 (by rwa [hγ₁, h, mul_zero, add_zero])
  refine homotopic_of_concentric hw₀ hw₁ (fun u hu hd => ?_) hγ₀ hγ₁
  have huv : u = v := by
    rcases le_max_iff.1 (Set.mem_Icc.1 hd).2 with h | h
    · exact Set.mem_singleton_iff.1 (h₀ ▸ ⟨mem_closedBall.2 h, hu⟩)
    · exact Set.mem_singleton_iff.1 (h₁ ▸ ⟨mem_closedBall.2 h, hu⟩)
  rw [huv, dist_self] at hd
  exact (lt_min (norm_pos_iff.2 hw₀) (norm_pos_iff.2 hw₁)).not_ge hd.1

variable {b : ↥Vᶜ} {g : FundamentalGroup ↥Vᶜ b}

/-- If an element represents one circle that encloses all punctures, it represents one about `0`. -/
theorem representsLoop_iff_of_subset_ball {z₀ w : ℂ} (h : V ⊆ ball z₀ ‖w‖) :
    RepresentsLoop g (circleMap z₀ w (notMem_of_subset_ball h)) ↔ ∃ (r : ℝ) (γ : C(Circle, ↥Vᶜ)),
      V ⊆ ball 0 r ∧ (∀ z, (γ z : ℂ) = r * z) ∧ RepresentsLoop g γ := by
  constructor
  · intro hg
    have hr : V ⊆ ball 0 ‖((‖z₀‖ + ‖w‖ : ℝ) : ℂ)‖ := fun v hv => by
      have := mem_ball_iff_norm.1 (h hv)
      rw [norm_real, Real.norm_of_nonneg (by positivity), mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' v z₀]
    refine ⟨‖z₀‖ + ‖w‖, circleMap 0 _ (notMem_of_subset_ball hr), ?_, fun z => ?_,
      hg.of_homotopic (homotopic_of_subset_ball h hr (fun _ => rfl) fun _ => rfl)⟩
    · rwa [norm_real, Real.norm_of_nonneg (by positivity)] at hr
    · simp [circleMap, mul_comm]
  · rintro ⟨r, γ, hr, hγ, hg⟩
    have hr' : V ⊆ ball 0 ‖(r : ℂ)‖ :=
      hr.trans (ball_subset_ball (norm_real r ▸ Real.le_norm_self r))
    exact hg.of_homotopic (homotopic_of_subset_ball hr' h
      (fun z => by rw [hγ, zero_add, mul_comm]) fun _ => rfl)

/-- If an element represents one circle about `v` that encloses no other puncture, it represents one
that starts on the right of `v`. -/
theorem representsLoop_iff_of_inter_eq {v w : ℂ} (h : closedBall v ‖w‖ ∩ V = {v}) (hw : w ≠ 0) :
    RepresentsLoop g (circleMap v w (notMem_of_inter_eq h hw)) ↔ ∃ (r : ℝ) (γ : C(Circle, ↥Vᶜ)),
      closedBall v r ∩ V = {v} ∧ (∀ z, (γ z : ℂ) = v + r * z) ∧ RepresentsLoop g γ := by
  constructor
  · intro hg
    have hr : closedBall v ‖(‖w‖ : ℂ)‖ ∩ V = {v} := by rwa [norm_real, norm_norm]
    exact ⟨_, circleMap v _ (notMem_of_inter_eq hr (by simpa using hw)), h,
      fun z => by simp [circleMap, mul_comm],
      hg.of_homotopic (homotopic_of_inter_eq h hr (fun _ => rfl) fun _ => rfl)⟩
  · rintro ⟨r, γ, hr, hγ, hg⟩
    have hv : v ∈ closedBall v r ∩ V := hr.symm ▸ Set.mem_singleton v
    have hr' : closedBall v ‖(r : ℂ)‖ ∩ V = {v} := by
      rwa [norm_real, Real.norm_of_nonneg (nonempty_closedBall.1 ⟨v, hv.1⟩)]
    exact hg.of_homotopic (homotopic_of_inter_eq hr' h (fun z => by rw [hγ, mul_comm]) fun _ => rfl)

end Circles

variable {n : ℕ}

/-- The inclusion of the plane in the sphere carries the plane without `0, …, n - 1` to the sphere
without these points and the point at infinity. -/
def toSphere (n : ℕ) : ↥(natPoints n)ᶜ ≃ₜ Compl n :=
  (Homeomorph.setCongr (Set.ext fun _ => coe_mem_branchSet.not.symm)).trans
    (OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphOfSubsetRange fun x hx =>
      (exists_coe_of_mem_compl ⟨x, hx⟩).imp fun _ h => h.1)

/-- The image of a point of the plane. -/
@[simp] theorem coe_toSphere (z : ↥(natPoints n)ᶜ) : (toSphere n z : OnePoint ℂ) = (z : ℂ) := rfl

/-- All loops on the sphere along a closed curve of the plane, carried to the base point, go to
conjugates of the image of `g` exactly when `g` represents the closed curve. -/
theorem forall_isConj_iff {b : ↥(natPoints n)ᶜ} {G : Type*} [Group G]
    (φ : FundamentalGroup (Compl n) (toSphere n b) ≃* G) {g : FundamentalGroup ↥(natPoints n)ᶜ b}
    {x : G} (hg : φ (map (toSphere n : C(_, Compl n)) b g) = x) {f : unitInterval → ℂ}
    {γ : C(Circle, ↥(natPoints n)ᶜ)} (hf : ∀ t, f t = γ (Circle.exp (2 * Real.pi * t))) :
    (∀ {q : Compl n} (μ : Path q q) (a : Path q (toSphere n b)),
      (∀ t, (μ t : OnePoint ℂ) = (f t : ℂ)) →
        IsConj (φ (fundamentalGroupMulEquivOfPath a (fromPath (.mk μ)))) x) ↔
      RepresentsLoop g γ := by
  have := pathConnectedSpace_compl n
  have key : ∀ {q : Compl n} (μ : Path q q) (a : Path q (toSphere n b)),
      (∀ t, (μ t : OnePoint ℂ) = (f t : ℂ)) →
        (IsConj (φ (fundamentalGroupMulEquivOfPath a (fromPath (.mk μ)))) x ↔
          RepresentsLoop g γ) := fun μ a hμ => by
    have h : RepresentsLoop (fundamentalGroupMulEquivOfPath a (fromPath (.mk μ)))
        ((toSphere n : C(_, _)).comp γ) :=
      (representsLoop_mulEquivOfPath_iff a).2 <| representsLoop_fromPath μ _ fun t =>
        Subtype.ext ((congrArg _ (hf t)).symm.trans (hμ t).symm)
    rw [← representsLoop_map_homeomorph_iff (toSphere n), h.iff_isConj, ← hg]
    exact ⟨fun h => by simpa using φ.symm.toMonoidHom.map_isConj h, φ.toMonoidHom.map_isConj⟩
  refine ⟨fun h => ?_, fun h q μ a hμ => (key μ a hμ).2 h⟩
  let μ := circleLoop ((toSphere n : C(_, Compl n)).comp γ)
  have hμ : ∀ t, (μ t : OnePoint ℂ) = (f t : ℂ) := fun t => congrArg _ (hf t).symm
  exact (key μ (PathConnectedSpace.somePath _ _) hμ).1 (h μ _ hμ)

/-- The disc of radius `1 / 8` about one of the points `0, …, n - 1` contains no other. -/
theorem closedBall_inter_natPoints (i : Fin n) :
    closedBall ((i : ℕ) : ℂ) ‖(-((1 / 8 : ℝ) * I) : ℂ)‖ ∩ natPoints n = {((i : ℕ) : ℂ)} := by
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.2 ⟨mem_closedBall_self (norm_nonneg _), i, rfl⟩)
  rintro _ ⟨h, j, rfl⟩
  have e : ((j : ℕ) : ℂ) - (i : ℕ) = (((j : ℕ) - (i : ℕ) : ℤ) : ℂ) := by simp
  rw [mem_closedBall_iff_norm, e, norm_intCast, norm_neg, norm_mul, norm_I, mul_one, norm_real] at h
  have h0 : |(((j : ℕ) - (i : ℕ) : ℤ) : ℝ)| < 1 := h.trans_lt (by norm_num)
  have h1 : |((j : ℕ) - (i : ℕ) : ℤ)| < 1 := by exact_mod_cast h0
  have h2 := Int.abs_lt_one_iff.1 h1
  simp [show (j : ℕ) = i by omega]

/-- The circle about the middle of the points `0, …, n - 1` along which the proofs run encloses
them. -/
theorem natPoints_subset_ball (n : ℕ) :
    natPoints n ⊆ ball (rimCentre n : ℂ) ‖(-((n / 2 : ℝ) * I) : ℂ)‖ := by
  rintro _ ⟨k, rfl⟩
  have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.2
  have e : ((k : ℕ) : ℂ) - rimCentre n = ((k - ((n : ℝ) - 1) / 2 : ℝ) : ℂ) := by simp [rimCentre]
  have hn : ‖(-((n / 2 : ℝ) * I) : ℂ)‖ = n / 2 := by simp
  rw [mem_ball_iff_norm, e, norm_real, hn, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℕ))]

/-- **Free bases and geometric bases.** Let `φ` be an isomorphism of the fundamental group of the
sphere without `0, …, n - 1` and `∞` with the free group, and let `g i` be the elements of the group
of the plane that `φ` carries to the generators. Then `φ` is a free basis in the sense of the proofs
exactly when the `g i` are a geometric basis in the official sense. -/
theorem isFreeBasis_iff {c : Fin n ≃ natPoints n} (hc : ∀ i, (c i : ℂ) = (i : ℕ))
    {b : ↥(natPoints n)ᶜ} {φ : FundamentalGroup (Compl n) (toSphere n b) ≃* FreeGroup (Fin n)}
    {g : Fin n → FundamentalGroup ↥(natPoints n)ᶜ b}
    (hg : ∀ i, φ (map (toSphere n : C(_, Compl n)) b (g i)) = .of i) :
    IsFreeBasis φ ↔ IsGeometricBasis c g := by
  have hprod : φ (map (toSphere n : C(_, Compl n)) b (List.ofFn g).prod⁻¹) =
      (List.ofFn FreeGroup.of).prod⁻¹ := by
    rw [map_inv, map_inv, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 3
    exact funext hg
  have hI : (-((1 / 8 : ℝ) * I) : ℂ) ≠ 0 := by simp
  let rim := circleMap _ _ (notMem_of_subset_ball (natPoints_subset_ball n))
  let rim' : C(Circle, ↥(natPoints n)ᶜ) := ⟨fun z => rim z⁻¹, by fun_prop⟩
  have h1 : IsFreeBasis φ ↔ (∀ k, RepresentsLoop (g k)
      (circleMap _ _ (notMem_of_inter_eq (closedBall_inter_natPoints k) hI))) ∧
      RepresentsLoop (List.ofFn g).prod⁻¹ rim' := by
    refine and_congr (forall_congr' fun k => forall_isConj_iff φ (hg k) fun t => ?_)
      (forall_isConj_iff φ hprod fun t => ?_)
    · simp [slotCircle_apply, circleMap, Circle.coe_exp]
      ring
    · have e : exp (2 * Real.pi * (1 - t) * I) = (exp (2 * Real.pi * t * I))⁻¹ := by
        rw [mul_sub, sub_mul, mul_one, exp_sub, exp_two_pi_mul_I, one_div]
      simp [rim', rim, circleMap, rimCircle, e]
      ring
  have h2 : RepresentsLoop (List.ofFn g).prod⁻¹ rim' ↔ RepresentsLoop (List.ofFn g).prod rim :=
    ⟨fun h => inv_inv (List.ofFn g).prod ▸ h.inv fun z => by simp [rim'],
      fun h => h.inv fun _ => rfl⟩
  have h3 : Function.Bijective (FreeGroup.lift g) := by
    have e : (φ.toMonoidHom.comp (map (toSphere n : C(_, Compl n)) b)).comp (FreeGroup.lift g) =
        MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by simpa using hg i
    have h4 := φ.bijective.comp (map_homeomorph_bijective (toSphere n) b)
    refine (h4.of_comp_iff' _).1 ?_
    convert Function.bijective_id
    exact congrArg DFunLike.coe e
  rw [h1, h2, representsLoop_iff_of_subset_ball (natPoints_subset_ball n), forall_congr' fun k =>
    representsLoop_iff_of_inter_eq (closedBall_inter_natPoints k) hI]
  simp only [← hc]
  exact ⟨fun h => ⟨h3, h.1, h.2⟩, fun h => ⟨h.2, h.3⟩⟩

end Published2.Links.PuncturedPlane
