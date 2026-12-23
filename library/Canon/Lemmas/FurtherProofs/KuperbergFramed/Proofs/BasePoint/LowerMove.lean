/-
The base point of a lower circle of a framed Heegaard diagram moves to any other point.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.LocalPass
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BasePoint.SmoothCircles

/-!
# The base point of a lower circle

The scalar of a framed Heegaard diagram does not depend on the base point of a lower circle. With
another base point off the upper circles the diagram presents a homotopic framing with this scalar.

## Main results

* `IsLooseElement.hasScalarAt`: the scalar for another base point of one lower circle.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology Real

universe v u

namespace FurtherProofs.KuperbergFramed

/-- A property of real numbers which is locally constant on a dense set is constant on this set. -/
theorem forall_of_eventually_iff {T : ℝ → Prop} {S : Set ℝ} (hS : Dense S)
    (h : ∀ x, ∃ N ∈ 𝓝 x, ∀ s ∈ N, ∀ s' ∈ N, s ∈ S → s' ∈ S → T s → T s') {s s' : ℝ} (hs : s ∈ S)
    (hs' : s' ∈ S) (hT : T s) : T s' := by
  have hopen : IsOpen {x | ∀ᶠ s in 𝓝 x, s ∈ S → T s} := isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed {x | ∀ᶠ s in 𝓝 x, s ∈ S → T s} := by
    refine ⟨isOpen_iff_eventually.2 fun x hx => ?_⟩
    obtain ⟨N, hN, h1⟩ := h x
    filter_upwards [eventually_eventually_nhds.2 hN] with y hy hy'
    obtain ⟨s, hsS, hsN, hsT⟩ := hS.inter_nhds_nonempty (hy.and hy')
    exact hx (Filter.mem_of_superset hN fun s' hs' hs'S => h1 s hsN s' hs' hsS hs'S (hsT hsS))
  have h2 : {x | ∀ᶠ s in 𝓝 x, s ∈ S → T s} = univ := by
    refine IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s, ?_⟩
    obtain ⟨N, hN, h1⟩ := h s
    exact Filter.mem_of_superset hN fun s' hs' hs'S => h1 s (mem_of_mem_nhds hN) s' hs' hs hs'S hT
  exact (h2.symm ▸ mem_univ s' : s' ∈ {x | ∀ᶠ s in 𝓝 x, s ∈ S → T s}).self_of_nhds hs'

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {z : End (𝟙_ C)} {i₀ : Fin g} {c : Circle → M}

/-- Near every parameter of a smooth circle, the scalar is the same for all base points with nearby
parameters which are off the upper circles. -/
theorem IsLooseElement.exists_nhds_forall (hz : IsLooseElement P o F h α β χ z)
    (hc : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c) (hr : range c = range (α i₀)) (x : ℝ)
    (hx : ∀ j w, c (Circle.exp x) = β j w → ∃ s, ∃ u ∈ Ioo 0 (2 * π), Circle.exp s = Circle.exp x ∧
      Circle.exp u = w ∧ ∃ V W : EuclideanSpace ℝ (Fin 3),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => c (Circle.exp t)) s (1 : ℝ) = V ∧
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => β j (Circle.exp t)) u (1 : ℝ) = W ∧
            LinearIndependent ℝ ![V, W]) :
    ∃ N ∈ 𝓝 x, ∀ s ∈ N, ∀ s' ∈ N, (∀ j w, β j w ≠ c (Circle.exp s)) →
      (∀ j w, β j w ≠ c (Circle.exp s')) → HasScalarAt P o F h α β χ z i₀ (c (Circle.exp s)) →
        HasScalarAt P o F h α β χ z i₀ (c (Circle.exp s')) := by
  obtain ⟨hc1, -, hc2, -⟩ := hc.comp_circleExp (by simp)
  have hrot : ∀ s, range (fun w => c (Circle.exp s * w)) = range (α i₀) := fun s =>
    ((Equiv.mulLeft (Circle.exp s)).surjective.range_comp c).trans hr
  have hreg : ∀ s, ∀ u : Circle, IsBasedCircle (𝓡 3) fun w => c (Circle.exp s * (u * w)) :=
    fun s u => by simpa only [mul_assoc] using isBasedCircle_mul hc (Circle.exp s * u)
  have hvel : ∀ {s ε : ℝ} {V W : EuclideanSpace ℝ (Fin 3)} {f : ℝ → M},
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => c (Circle.exp t)) s (1 : ℝ) = V →
        (∀ t, f t = c (Circle.exp (s + ε * t))) → ε • V = W →
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f 0 (1 : ℝ) = W := fun {s ε V W f} hV hf hW => by
    obtain rfl : f = fun t => c (Circle.exp (s + ε * t)) := funext hf
    exact (mfderiv_comp_affine (c := fun t => c (Circle.exp t)) (by ring)
      (hc1.mdifferentiableAt (by simp)) hV).trans hW
  by_cases h0 : ∃ j w, c (Circle.exp x) = β j w
  · obtain ⟨j, w, e⟩ := h0
    obtain ⟨s, u, hu, hs, rfl, V, W, hV, hW, hVW⟩ := hx j w e
    obtain ⟨r₁, hr₁, h1⟩ := hz.exists_forall_pass (γ := fun w => c (Circle.exp s * w)) (hreg s)
      (hrot s) hu (by rw [mul_one, hs, e]) (V := V)
      (hvel hV (fun t => by rw [one_mul, Circle.exp_add]) (one_smul ℝ V)) hW hVW
    obtain ⟨r₂, hr₂, h2⟩ := hz.exists_forall_pass (γ := fun w => c (Circle.exp s * w⁻¹))
      (fun u => by simpa only [mul_inv] using (hreg s u⁻¹).inv)
      (((Equiv.inv Circle).surjective.range_comp fun w => c (Circle.exp s * w)).trans (hrot s)) hu
      (by rw [inv_one, mul_one, hs, e]) (V := -V)
      (hvel hV (fun t => by rw [neg_one_mul, Circle.exp_add, Circle.exp_neg]) (neg_one_smul ℝ V)) hW
      (LinearIndependent.pair_neg_left_iff.2 hVW)
    have e1 : ∀ y, c (Circle.exp y) = c (Circle.exp s * Circle.exp (y - x)) := fun y => by
      rw [hs, ← Circle.exp_add, add_sub_cancel]
    have e2 : ∀ y, c (Circle.exp y) = c (Circle.exp s * (Circle.exp (x - y))⁻¹) := fun y => by
      rw [hs, ← Circle.exp_neg, ← Circle.exp_add, neg_sub, add_sub_cancel]
    have h3 : ∀ y ∈ Ioo (x - min r₁ r₂) x, ∀ y' ∈ Ioo x (x + min r₁ r₂),
        (HasScalarAt P o F h α β χ z i₀ (c (Circle.exp y)) ↔
          HasScalarAt P o F h α β χ z i₀ (c (Circle.exp y'))) := fun y hy y' hy' => by
      have := min_le_left r₁ r₂
      have := min_le_right r₁ r₂
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [e1] at h ⊢
        exact h1 _ ⟨by linarith [hy.1], sub_neg.2 hy.2⟩ _ ⟨sub_pos.2 hy'.1, by linarith [hy'.2]⟩ h
      · rw [e2] at h ⊢
        exact h2 _ ⟨by linarith [hy'.2], sub_neg.2 hy'.1⟩ _ ⟨sub_pos.2 hy.2, by linarith [hy.1]⟩ h
    have hr0 := lt_min hr₁ hr₂
    have h4 : x - min r₁ r₂ / 2 ∈ Ioo (x - min r₁ r₂) x := ⟨by linarith, by linarith⟩
    have h5 : x + min r₁ r₂ / 2 ∈ Ioo x (x + min r₁ r₂) := ⟨by linarith, by linarith⟩
    have hne : ∀ y, (∀ j w, β j w ≠ c (Circle.exp y)) → y ≠ x := fun y hy h => hy j _ (h ▸ e.symm)
    refine ⟨Ioo (x - min r₁ r₂) (x + min r₁ r₂), Ioo_mem_nhds (by linarith) (by linarith),
      fun y hy y' hy' hyβ hyβ' h => ?_⟩
    rcases lt_or_gt_of_ne (hne y hyβ) with h6 | h6 <;>
      rcases lt_or_gt_of_ne (hne y' hyβ') with h7 | h7
    · exact (h3 _ ⟨hy'.1, h7⟩ _ h5).2 ((h3 _ ⟨hy.1, h6⟩ _ h5).1 h)
    · exact (h3 _ ⟨hy.1, h6⟩ _ ⟨h7, hy'.2⟩).1 h
    · exact (h3 _ ⟨hy'.1, h7⟩ _ ⟨h6, hy.2⟩).2 h
    · exact (h3 _ h4 _ ⟨h7, hy'.2⟩).1 ((h3 _ h4 _ ⟨h6, hy.2⟩).2 h)
  · push Not at h0
    have hV0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => c (Circle.exp t)) x (1 : ℝ) ≠ 0 := fun h =>
      hc2 x (ContinuousLinearMap.ext_ring h)
    obtain ⟨r, hr0, h1⟩ := hz.exists_forall_move (γ := fun w => c (Circle.exp x * w)) (hreg x)
      (hrot x) (fun j w => by
        rw [mul_one]
        exact (h0 j w).symm)
      (hvel rfl (fun t => by rw [one_mul, Circle.exp_add]) (one_smul ℝ _)) hV0
    have e1 : ∀ y, c (Circle.exp y) = c (Circle.exp x * Circle.exp (y - x)) := fun y => by
      rw [← Circle.exp_add, add_sub_cancel]
    refine ⟨Ioo (x - r) (x + r), Ioo_mem_nhds (by linarith) (by linarith),
      fun y hy y' hy' _ _ h => ?_⟩
    rw [e1] at h ⊢
    exact h1 _ ⟨by linarith [hy.1], by linarith [hy.2]⟩ _
      ⟨by linarith [hy'.1], by linarith [hy'.2]⟩ h

/-- **Another base point on a lower circle.** The scalar of a diagram is the same for every base
point of a lower circle which is off the upper circles. -/
theorem IsLooseElement.hasScalarAt (hz : IsLooseElement P o F h α β χ z) {p : M}
    (hp : p ∈ range (α i₀)) (hβ : ∀ j w, β j w ≠ p) : HasScalarAt P o F h α β χ z i₀ p := by
  obtain ⟨hfin, hbase⟩ := hz.finite_common
  obtain ⟨a, ha, hcross⟩ := hz.exists_smoothCircles
  obtain ⟨ha₀, hr⟩ := ha i₀
  have hF : IsFraming o F := by
    obtain ⟨-, _, _, _, _, _, _, hC, -⟩ := hz
    exact hC.isFraming
  have h0 : HasScalarAt P o F h α β χ z i₀ (α i₀ 1) :=
    ⟨F, α, β, .refl hF, hz, fun i => ⟨rfl, fun _ => rfl⟩, rfl, fun j => ⟨rfl, rfl⟩⟩
  obtain ⟨w₁, hw₁⟩ : α i₀ 1 ∈ range (a i₀) := hr ▸ mem_range_self 1
  obtain ⟨w₂, rfl⟩ : p ∈ range (a i₀) := hr ▸ hp
  obtain ⟨s₁, rfl⟩ : ∃ s, Circle.exp s = w₁ := ⟨_, Circle.exp_arg w₁⟩
  obtain ⟨s₂, rfl⟩ : ∃ s, Circle.exp s = w₂ := ⟨_, Circle.exp_arg w₂⟩
  rw [← hw₁] at h0
  refine forall_of_eventually_iff
    (T := fun s => HasScalarAt P o F h α β χ z i₀ (a i₀ (Circle.exp s)))
    (S := {s | ∀ j w, β j w ≠ a i₀ (Circle.exp s)}) (fun x => ?_) (fun x => ?_)
    (fun j w e => (hbase i₀ j w).1 (hw₁.symm.trans e.symm)) hβ h0
  · have hK := (hfin.subset (sdiff_subset (t := {a i₀ (Circle.exp x)}))).isClosed.isOpen_compl
    have hcont : Continuous fun s : ℝ => a i₀ (Circle.exp s) :=
      ha₀.isEmbedding.continuous.comp Circle.exp.continuous
    have h1 : ∀ᶠ s in 𝓝[≠] x, ∀ j w, β j w ≠ a i₀ (Circle.exp s) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hcont.continuousAt.eventually_mem
        (hK.mem_nhds fun h => h.2 rfl)), nhdsWithin_le_nhds (Ioo_mem_nhds (sub_lt_self x
          Real.pi_pos) (lt_add_of_pos_right x Real.pi_pos))] with s hs hs' hsx j w e
      exact hs' ⟨⟨⟨i₀, hr ▸ mem_range_self _⟩, j, w, e⟩, fun h => hs (Circle.exp_injOn_Ico
        (by linarith) ⟨hsx.1.le, hsx.2⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        (ha₀.isEmbedding.injective h))⟩
    exact mem_closure_iff_frequently.2 (h1.frequently.filter_mono nhdsWithin_le_nhds)
  · exact hz.exists_nhds_forall ha₀ hr x fun j w e => hcross i₀ j _ w e

/-- **Other base points on the lower circles**: the scalar for the same circles with other
parameters, where the base points of the lower circles may move. -/
theorem IsLooseElement.exists_of_lower_range_forall_eq (hz : IsLooseElement P o F h α β χ z)
    {α' : Fin g → Circle → M} (hα' : ∀ i, IsBasedCircle (𝓡 3) (α' i))
    (hr : ∀ i, range (α' i) = range (α i)) (hβ : ∀ i j w, β j w ≠ α' i 1) :
    ∃ F', FramingHomotopic o F F' ∧ IsLooseElement P o F' h α' β χ z := by
  classical
  have key : ∀ s : Finset (Fin g), ∃ F' α₁ β₁, FramingHomotopic o F F' ∧
      IsLooseElement P o F' h α₁ β₁ χ z ∧ (∀ i, range (α₁ i) = range (α i) ∧
        α₁ i 1 = if i ∈ s then α' i 1 else α i 1) ∧
          ∀ j, range (β₁ j) = range (β j) ∧ β₁ j 1 = β j 1 := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨-, _, _, _, _, _, _, hC, -⟩ := id hz
      exact ⟨F, α, β, .refl hC.isFraming, hz, fun i => ⟨rfl, by simp⟩, fun j => ⟨rfl, rfl⟩⟩
    | insert i₀ s hi₀ ih =>
      obtain ⟨F₁, α₁, β₁, hF₁, hz₁, h1, h2⟩ := ih
      obtain ⟨F₂, α₂, β₂, hF₂, hz₂, h3, h4, h5⟩ := hz₁.hasScalarAt (i₀ := i₀) (p := α' i₀ 1)
        (by rw [(h1 i₀).1, ← hr]; exact mem_range_self 1) fun j w e => by
          obtain ⟨w', hw'⟩ := (h2 j).1.le (mem_range_self w)
          exact hβ i₀ j w' (hw'.trans e)
      refine ⟨F₂, α₂, β₂, hF₁.trans hF₂, hz₂, fun i => ⟨(h3 i).1.trans (h1 i).1, ?_⟩, fun j =>
        ⟨(h5 j).1.trans (h2 j).1, (h5 j).2.trans (h2 j).2⟩⟩
      by_cases hi : i = i₀
      · rw [hi, h4, if_pos (Finset.mem_insert_self i₀ s)]
      · rw [(h3 i).2 hi, (h1 i).2]
        simp [hi]
  obtain ⟨F₁, α₁, β₁, hF₁, hz₁, h1, h2⟩ := key Finset.univ
  obtain ⟨F₂, hF₂, hz₂⟩ := hz₁.exists_of_range_eq (Equiv.refl _) (Equiv.refl _) hα'
    hz.isBasedCircle.2 (fun i => (hr i).trans (h1 i).1.symm) (fun j => (h2 j).1.symm)
    (fun i => by rw [Equiv.refl_apply, (h1 i).2, if_pos (Finset.mem_univ i)])
    fun j => (h2 j).2.symm
  exact ⟨F₂, hF₁.trans hF₂, hz₂⟩

end FurtherProofs.KuperbergFramed
