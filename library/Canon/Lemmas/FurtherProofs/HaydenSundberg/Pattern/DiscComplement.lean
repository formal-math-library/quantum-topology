/-
Complements of disjoint flat discs in simply connected spaces.
-/
import Canon.Lemmas.FundamentalGroup.PathValue
import Canon.Lemmas.FundamentalGroup.VanKampenFree
import Canon.Lemmas.Topology.ConvexPuncture

/-!
# Complements of disjoint flat discs

A simply connected space stays simply connected when a closed set is removed that has an open
neighbourhood in which its complement is simply connected.  Flat discs in three-space are such
sets: pushing the points off the disc away from its centre shows that the complement of the disc
in a slightly larger cylinder is that of a point, up to homotopy.

## Main results

* `FurtherProofs.HaydenSundberg.isSimplyConnected_compl_iUnion`: finitely many closed sets.
* `FurtherProofs.HaydenSundberg.isSimplyConnected_ball_diff`: a star-shaped set in a ball.
-/

noncomputable section

open Set Metric Topology Function

namespace FurtherProofs.HaydenSundberg

/-- A simply connected space stays simply connected when a closed set is removed that has an open
neighbourhood in which its complement is simply connected. -/
theorem isSimplyConnected_compl {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    {D B : Set X} (hD : IsClosed D) (hB : IsOpen B) (hDB : D ⊆ B) (hBc : IsPathConnected B)
    (h : IsSimplyConnected (B \ D)) : IsSimplyConnected Dᶜ := by
  have hUV : Dᶜ ∪ B = univ := eq_univ_of_forall fun x =>
    (em (x ∈ D)).elim (fun h => Or.inr (hDB h)) Or.inl
  have hI : Dᶜ ∩ B = B \ D := by rw [sdiff_eq, inter_comm]
  have hIc : IsPathConnected (Dᶜ ∩ B) := hI ▸ h.isPathConnected
  have hUc : IsPathConnected Dᶜ := isPathConnected_of_isOpen_union_of_inter hD.isOpen_compl hB hUV hIc
  obtain ⟨x₀, hx₀U, hx₀V⟩ := hIc.nonempty
  have hsub : Subsingleton (FundamentalGroup ↥(Dᶜ ∩ B) ⟨x₀, hx₀U, hx₀V⟩) := by
    have : SimplyConnectedSpace ↥(Dᶜ ∩ B) := by rw [hI]; exact h
    infer_instance
  obtain ⟨f, ⟨hf, -⟩, -⟩ :=
    FundamentalGroup.existsUnique_monoidHom_of_isOpen_union_of_subsingleton hD.isOpen_compl hB hUV
      hUc hBc hIc hx₀U hx₀V hsub (MonoidHom.id _) 1
  have htriv : Subsingleton (FundamentalGroup ↥Dᶜ ⟨x₀, hx₀U⟩) := by
    refine subsingleton_of_forall_eq 1 fun a => ?_
    rw [← MonoidHom.id_apply _ a, ← hf, MonoidHom.comp_apply,
      Subsingleton.elim (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Dᶜ, X)) ⟨x₀, hx₀U⟩ a) 1, map_one]
  have : PathConnectedSpace ↥Dᶜ := isPathConnected_iff_pathConnectedSpace.1 hUc
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have := (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (⟨x₀, hx₀U⟩ : ↥Dᶜ) x)).symm.toEquiv.subsingleton
  exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))

/-- A simply connected open set stays simply connected when a closed set is removed that has an open
neighbourhood in which its complement is simply connected. -/
theorem isSimplyConnected_diff {X : Type*} [TopologicalSpace X] {O D B : Set X}
    (hO : IsSimplyConnected O) (hD : IsClosed D) (hB : IsOpen B) (hDB : D ⊆ B) (hBO : B ⊆ O)
    (hBc : IsPathConnected B) (h : IsSimplyConnected (B \ D)) : IsSimplyConnected (O \ D) := by
  have : SimplyConnectedSpace O := hO
  have hi : ∀ {A : Set X}, A ⊆ O → (Subtype.val : O → X) '' (Subtype.val ⁻¹' A) = A := fun hA => by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hA]
  have key := isSimplyConnected_compl (X := O) (hD.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (preimage_mono hDB)
    (by rw [IsInducing.subtypeVal.isPathConnected_iff, hi hBO]; exact hBc)
    (by rw [← preimage_sdiff, ← IsEmbedding.subtypeVal.isSimplyConnected_image,
          hi (sdiff_subset.trans hBO)]; exact h)
  rw [← preimage_compl, ← IsEmbedding.subtypeVal.isSimplyConnected_image,
    Subtype.image_preimage_coe] at key
  exact key

/-- **Removing finitely many disjoint sets.**  A simply connected space stays simply connected when
finitely many closed sets are removed each of which has an open neighbourhood, disjoint from the
other sets, in which its complement is simply connected. -/
theorem isSimplyConnected_compl_iUnion {X ι : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [Finite ι] {D B : ι → Set X} (hD : ∀ i, IsClosed (D i)) (hB : ∀ i, IsOpen (B i))
    (hDB : ∀ i, D i ⊆ B i) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (D j))
    (hBc : ∀ i, IsPathConnected (B i)) (h : ∀ i, IsSimplyConnected (B i \ D i)) :
    IsSimplyConnected (⋃ i, D i)ᶜ := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, IsSimplyConnected (⋃ i ∈ s, D i)ᶜ by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), D i)ᶜ = univ by simp]
    exact (Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace
  | insert a s ha ih =>
    have e : (⋃ i ∈ insert a s, D i)ᶜ = (⋃ i ∈ s, D i)ᶜ \ D a := by
      ext x
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, mem_compl_iff, mem_union, mem_sdiff]
      tauto
    rw [e]
    refine isSimplyConnected_diff ih (hD a) (hB a) (hDB a) (fun x hx => ?_) (hBc a) (h a)
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi hxi => disjoint_left.1 (hdisj a i fun e => ha (e ▸ hi)) hx hxi

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The factor by which a point is pushed away from the origin: up to the norm `r`. -/
def pushFactor (r : ℝ) (x : E) : ℝ := max 1 (r / ‖x‖)

omit [NormedSpace ℝ E] in
theorem one_le_pushFactor (r : ℝ) (x : E) : 1 ≤ pushFactor r x := le_max_left _ _

theorem norm_pushFactor_smul {r : ℝ} {x : E} (hx : x ≠ 0) :
    ‖pushFactor r x • x‖ = max ‖x‖ r := by
  have hx' := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_pushFactor r x)), pushFactor,
    max_mul_of_nonneg _ _ hx'.le, one_mul, div_mul_cancel₀ _ hx'.ne']

/-- **A star-shaped set in a ball** of dimension at least three has a simply connected complement in
the ball, when it lies in a smaller ball. -/
theorem isSimplyConnected_ball_diff [FiniteDimensional ℝ E] (hE : 2 < Module.finrank ℝ E)
    {D : Set E} {ρ : ℝ} (hρ : ρ < 1) (hDρ : D ⊆ closedBall 0 ρ) (h0 : 0 ∈ D)
    (hD : StarConvex ℝ 0 D) : IsSimplyConnected (ball (0 : E) 1 \ D) := by
  obtain ⟨r, hρr, hr⟩ := exists_between hρ
  have hρ0 : 0 ≤ ρ := by simpa using hDρ h0
  have hr0 : 0 < r := hρ0.trans_lt hρr
  have hne : ∀ x ∈ ball (0 : E) 1 \ {0}, x ≠ 0 := fun x hx => hx.2
  have hsub : ball (0 : E) 1 \ D ⊆ ball (0 : E) 1 \ {0} := fun x hx =>
    ⟨hx.1, fun h => hx.2 (h ▸ h0)⟩
  have hcont : ContinuousOn (pushFactor r) (ball (0 : E) 1 \ {0}) :=
    ContinuousOn.sup continuousOn_const (continuousOn_const.div continuous_norm.continuousOn
      fun x hx => norm_ne_zero_iff.2 hx.2)
  -- points are pushed outwards inside the complement of the set
  have hstar : ∀ x ∉ D, ∀ c : ℝ, 1 ≤ c → c • x ∉ D := fun x hx c hc h => hx (by
    have := hD h (a := 1 - c⁻¹) (b := c⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ hc))
      (inv_nonneg.2 (zero_le_one.trans hc)) (by ring)
    simpa [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le hc).ne'] using this)
  have hball : ∀ x ∈ ball (0 : E) 1 \ {0}, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 + s * (pushFactor r x - 1)) • x ∈ ball (0 : E) 1 := fun x hx s hs => by
    have e : (1 + s * (pushFactor r x - 1)) • x = (1 - s) • x + s • (pushFactor r x • x) := by
      module
    rw [e]
    refine convex_ball (0 : E) 1 hx.1 ?_ (sub_nonneg.2 hs.2) hs.1 (by ring)
    rw [mem_ball_zero_iff, norm_pushFactor_smul (hne x hx)]
    exact max_lt (mem_ball_zero_iff.1 hx.1) hr
  have hfac : ∀ (x : E), ∀ s ∈ Icc (0 : ℝ) 1, 1 ≤ 1 + s * (pushFactor r x - 1) := fun x s hs =>
    le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 (one_le_pushFactor r x)))
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let f : C(↥(ball (0 : E) 1 \ D), ↥(ball (0 : E) 1 \ {0})) := ContinuousMap.inclusion hsub
  let g : C(↥(ball (0 : E) 1 \ {0}), ↥(ball (0 : E) 1 \ D)) :=
    ⟨fun x => ⟨pushFactor r (x : E) • (x : E), by
        simpa using hball x x.2 1 hone, fun h => by
          have := mem_closedBall_zero_iff.1 (hDρ h)
          rw [norm_pushFactor_smul (hne x x.2)] at this
          exact (hρr.trans_le (le_max_right _ _)).not_ge this⟩,
      ((continuousOn_iff_continuous_domRestrict.1 hcont).smul continuous_subtype_val).subtype_mk _⟩
  have hH : Continuous fun p : unitInterval × ↥(ball (0 : E) 1 \ {0}) =>
      (1 + (p.1 : ℝ) * (pushFactor r (p.2 : E) - 1)) • (p.2 : E) :=
    (continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
      (((continuousOn_iff_continuous_domRestrict.1 hcont).comp continuous_snd).sub
        continuous_const))).smul (continuous_subtype_val.comp continuous_snd)
  have hfg : (f.comp g).Homotopic (ContinuousMap.id _) := ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun p => ⟨(1 + (p.1 : ℝ) * (pushFactor r (p.2 : E) - 1)) • (p.2 : E),
          hball _ p.2.2 _ p.1.2, smul_ne_zero
            (zero_lt_one.trans_le (hfac _ _ p.1.2)).ne' (hne _ p.2.2)⟩
       continuous_toFun := hH.subtype_mk _
       map_zero_left := fun x => Subtype.ext (by simp)
       map_one_left := fun x => Subtype.ext (by
          show (1 + ((1 : unitInterval) : ℝ) * (pushFactor r (x : E) - 1)) • (x : E) =
            pushFactor r (x : E) • (x : E)
          simp) }⟩
  have hgf : (g.comp f).Homotopic (ContinuousMap.id _) := ContinuousMap.Homotopic.symm
    ⟨{ toFun := fun p => ⟨(1 + (p.1 : ℝ) * (pushFactor r (p.2 : E) - 1)) • (p.2 : E),
          hball _ (hsub p.2.2) _ p.1.2, hstar _ p.2.2.2 _ (hfac _ _ p.1.2)⟩
       continuous_toFun := (hH.comp (continuous_fst.prodMk (f.continuous.comp
          continuous_snd))).subtype_mk _
       map_zero_left := fun x => Subtype.ext (by simp)
       map_one_left := fun x => Subtype.ext (by
          show (1 + ((1 : unitInterval) : ℝ) * (pushFactor r (x : E) - 1)) • (x : E) =
            pushFactor r (x : E) • (x : E)
          simp) }⟩
  have : SimplyConnectedSpace ↥(ball (0 : E) 1 \ {0}) :=
    (convex_ball (0 : E) 1).isSimplyConnected_diff_singleton hE isOpen_ball (by simp)
  exact (ContinuousMap.HomotopyEquiv.mk f g hgf hfg).simplyConnectedSpace

end Ball

end FurtherProofs.HaydenSundberg

end
