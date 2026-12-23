/-
A closed curve that meets a plane diagram in two points and has crossings on both sides.
-/
import Canon.Lemmas.Analysis.ComplexCurveLocal
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Arcs
import Canon.Lemmas.FurtherNotions.PrimeDiagram.ChangeSides
import Canon.Lemmas.FurtherNotions.PrimeDiagram.LevelCurve

/-!
# A closed curve that cuts a plane diagram in two points

Two compact sets cover a plane diagram and have two inner points of its arcs in common.  Then a
smooth simple closed curve meets the diagram transversally in two points close to these.
-/

open Diagram Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {D : PlaneDiagram n}

/-- A regular simple closed curve in the plane, as a plane diagram without crossings. -/
def simpleClosed (c : ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c (2 * Real.pi)) (hd : ∀ t, deriv c t ≠ 0)
    (hinj : ∀ s t, c s = c t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) : PlaneDiagram 1 where
  toFun _ := c
  contDiff' _ := hc
  periodic' _ := hper
  deriv_ne_zero' _ := hd
  transversal' i j s t h hne := absurd ⟨Subsingleton.elim i j, hinj s t h⟩ hne
  no_triple' i j _ s t _ h _ := .inl ⟨Subsingleton.elim i j, hinj s t h⟩
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j s t h hne := absurd ⟨Subsingleton.elim i j, hinj s t h⟩ hne

theorem crossings_simpleClosed (c : ℝ → EuclideanSpace ℝ (Fin 2)) (hc hper hd hinj) :
    (simpleClosed c hc hper hd hinj).crossings = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨i, j, s, t, hs, ht, hne⟩ =>
    hne ⟨Subsingleton.elim i j, hinj s t (hs.trans ht.symm)⟩

namespace Arcs

variable (A : Arcs P D)

/-- Near an inner point of an arc the diagram consists of nearby points of this arc. -/
theorem eventually_exists_point {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ z in 𝓝 (A.point d θ), z ∈ ⋃ i, range (D i) →
      ∃ τ ∈ Ioo (-η) η, A.point d (θ + τ) = z := by
  obtain ⟨r, hr, hnear⟩ := ComplexCurve.exists_near_param_of_dist_lt Real.two_pi_pos
    (fun i => (D.contDiff i).continuous) D.periodic (A.point d θ) hη
  filter_upwards [ball_mem_nhds _ hr] with z hz hzD
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hzD
  obtain ⟨t', ht', htt⟩ := hnear i t hz
  have hs := A.simple d θ hθ i t' ht'
  have hdir : A.dir d * A.dir d = 1 := by rcases A.dir_eq d with h | h <;> rw [h] <;> norm_num
  refine ⟨A.dir d * (t - t'), ?_, ?_⟩
  · rw [mem_Ioo, ← abs_lt, abs_mul]
    rcases A.dir_eq d with h | h <;> rw [h] <;> simpa using htt
  · have h2 : A.start d + A.dir d * (θ + A.dir d * (t - t')) =
        A.start d + A.dir d * θ + (t - t') := by
      rw [mul_add, ← mul_assoc, hdir]
      ring
    rw [point, h2, D.apply_eq_of_sameParam (hs.symm.add_right (t - t')), add_sub_cancel]

/-- The velocity of an arc. -/
def velocity (d : P.Dart) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  A.dir d • deriv (D (A.comp d)) (A.start d + A.dir d * θ)

theorem hasDerivAt_point (d : P.Dart) (θ : ℝ) : HasDerivAt (A.point d) (A.velocity d θ) θ := by
  have h1 : HasDerivAt (fun θ => A.start d + A.dir d * θ) (A.dir d) θ := by
    simpa using ((hasDerivAt_id θ).const_mul (A.dir d)).const_add (A.start d)
  exact ((D.contDiff _).differentiable (by simp) _).hasDerivAt.scomp θ h1

theorem continuous_velocity (d : P.Dart) : Continuous (A.velocity d) := by
  have h := (D.contDiff (A.comp d)).continuous_deriv (by simp)
  exact (h.comp (by fun_prop : Continuous fun θ => A.start d + A.dir d * θ)).const_smul (A.dir d)

theorem dir_ne_zero (d : P.Dart) : A.dir d ≠ 0 := by
  rcases A.dir_eq d with h | h <;> rw [h] <;> norm_num

theorem velocity_ne_zero (d : P.Dart) (θ : ℝ) : A.velocity d θ ≠ 0 :=
  smul_ne_zero (A.dir_ne_zero d) (D.deriv_ne_zero _ _)

end Arcs

/-- **A closed curve that cuts a plane diagram in two points.** -/
theorem exists_curve_of_cut (A : Arcs P D) {F G K B : Set (EuclideanSpace ℝ (Fin 2))}
    (hF : IsCompact F) (hG : IsCompact G) (hK : IsClosed K) (hD : (⋃ i, range (D i)) ⊆ F ∪ G)
    (hDK : F ∪ G ⊆ (⋃ i, range (D i)) ∪ K) {d : Fin 2 → P.Dart} {θ : Fin 2 → ℝ}
    (hθ : ∀ j, θ j ∈ Ioo 0 (A.len (d j))) (hFG : F ∩ G ⊆ range fun j => A.point (d j) (θ j))
    (hKq : ∀ j, A.point (d j) (θ j) ∉ K) (hpast : ∀ j, ∀ᶠ t in 𝓝[<] (θ j), A.point (d j) t ∉ G)
    (hfut : ∀ j, ∀ᶠ t in 𝓝[>] (θ j), A.point (d j) t ∉ F) {t₁ : ℝ}
    (ht₁ : t₁ ∈ Ioo (θ 0) (A.len (d 0)))
    (hq : ∀ t ∈ Icc 0 t₁, A.point (d 0) t ≠ A.point (d 1) (θ 1)) (hB : IsClosed B)
    (hBc : IsPreconnected B) (hBG : B ⊆ F ∪ G) (hBq : ∀ j, A.point (d j) (θ j) ∉ B)
    (hB₁ : A.point (d 0) t₁ ∈ B) {b : EuclideanSpace ℝ (Fin 2)} (hb : b ∈ B)
    (hbc : b ∈ D.crossings) :
    ∃ C : PlaneDiagram 1, C.crossings = ∅ ∧ ((⋃ i, range (D i)) ∩ range (C 0)).ncard = 2 ∧
      (∀ i s t, D i s = C 0 t → D i s ∉ D.crossings ∧
        LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) ∧
      ∀ x ∉ range (C 0), ¬ Disjoint (connectedComponentIn (range (C 0))ᶜ x) D.crossings := by
  set φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  -- the arcs near the two points
  let w : Fin 2 → ℝ → ℂ := fun j t => φ (A.point (d j) (θ j + t))
  let v : Fin 2 → ℝ → ℂ := fun j t => φ (A.velocity (d j) (θ j + t))
  have hw : ∀ j t, HasDerivAt (w j) (v j t) t := fun j t =>
    (φ.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt (θ j + t)
      (A.hasDerivAt_point (d j) (θ j + t))).comp_const_add (θ j) t
  have hv : ∀ j, Continuous (v j) := fun j =>
    φ.continuous.comp ((A.continuous_velocity (d j)).comp (continuous_const.add continuous_id))
  have hw0 : ∀ j, w j 0 = φ (A.point (d j) (θ j)) := fun j => by simp [w]
  have hpt : ∀ j, Continuous fun τ => A.point (d j) (θ j + τ) := fun j =>
    (A.continuous_point (d j)).comp (continuous_const.add continuous_id)
  have hne : A.point (d 0) (θ 0) ≠ A.point (d 1) (θ 1) := hq _ ⟨(hθ 0).1.le, ht₁.1.le⟩
  -- the two sides near the two points
  have hnear : ∀ j, ∀ η > 0, ∀ᶠ z in 𝓝 (w j 0), φ.symm z ∈ F ∪ G →
      ∃ τ ∈ Ioo (-η) η, w j τ = z := by
    intro j η hη
    have h1 : Tendsto φ.symm (𝓝 (w j 0)) (𝓝 (A.point (d j) (θ j))) := by
      rw [hw0]
      exact φ.symm.continuous.tendsto' _ _ (φ.symm_apply_apply _)
    filter_upwards [h1.eventually (A.eventually_exists_point (hθ j) hη),
      h1.eventually (hK.isOpen_compl.mem_nhds (hKq j))] with z h2 h3 hz
    obtain ⟨τ, hτ, he⟩ := h2 ((hDK hz).resolve_right h3)
    exact ⟨τ, hτ, (congrArg φ he).trans (φ.apply_symm_apply z)⟩
  have hwF : ∀ j, ∀ η > 0, ∀ᶠ z in 𝓝 (w j 0), z ∈ φ '' F → ∃ τ ∈ Ioc (-η) 0, w j τ = z := by
    intro j η hη
    obtain ⟨e, he, hej⟩ := (nhdsGT_basis (θ j)).eventually_iff.1 (hfut j)
    filter_upwards [hnear j (min η (e - θ j)) (lt_min hη (sub_pos.2 he))] with z hz hzF
    obtain ⟨x, hx, rfl⟩ := hzF
    obtain ⟨τ, hτ, h⟩ := hz (.inl (by rwa [φ.symm_apply_apply]))
    refine ⟨τ, ⟨by linarith [hτ.1, min_le_left η (e - θ j)], not_lt.1 fun h0 => ?_⟩, h⟩
    refine hej (x := θ j + τ) ⟨by linarith, by linarith [hτ.2, min_le_right η (e - θ j)]⟩ ?_
    rwa [φ.injective h]
  have hwG : ∀ j, ∀ η > 0, ∀ᶠ z in 𝓝 (w j 0), z ∈ φ '' G → ∃ τ ∈ Ico 0 η, w j τ = z := by
    intro j η hη
    obtain ⟨e, he, hej⟩ := (nhdsLT_basis (θ j)).eventually_iff.1 (hpast j)
    filter_upwards [hnear j (min η (θ j - e)) (lt_min hη (sub_pos.2 he))] with z hz hzG
    obtain ⟨x, hx, rfl⟩ := hzG
    obtain ⟨τ, hτ, h⟩ := hz (.inr (by rwa [φ.symm_apply_apply]))
    refine ⟨τ, ⟨not_lt.1 fun h0 => ?_, by linarith [hτ.2, min_le_left η (θ j - e)]⟩, h⟩
    refine hej (x := θ j + τ) ⟨by linarith [hτ.1, min_le_right η (θ j - e)], by linarith⟩ ?_
    rwa [φ.injective h]
  -- how close the curve comes to the two points
  obtain ⟨η, hη, hηb⟩ : ∃ η > 0, ∀ τ ∈ Ioo 0 η, θ 0 + τ < t₁ ∧
      A.point (d 1) (θ 1 + τ) ∉ A.point (d 0) '' Icc 0 t₁ ∧
      ∀ j, θ j + τ < A.len (d j) ∧ A.point (d j) (θ j + τ) ∉ B := by
    have hopen : ∀ j (U : Set (EuclideanSpace ℝ (Fin 2))), IsOpen U → A.point (d j) (θ j) ∈ U →
        ∀ᶠ τ in 𝓝 0, A.point (d j) (θ j + τ) ∈ U := fun j U hU h =>
      ((hpt j).tendsto' 0 _ (by rw [add_zero])).eventually (hU.mem_nhds h)
    have hlt : ∀ a b : ℝ, a < b → ∀ᶠ τ in 𝓝 0, a + τ < b := fun a b h =>
      ((continuous_const.add continuous_id).tendsto' 0 a (add_zero a)).eventually (gt_mem_nhds h)
    have hK' : IsClosed (A.point (d 0) '' Icc 0 t₁) :=
      (isCompact_Icc.image (A.continuous_point _)).isClosed
    have hall := (((hlt _ _ ht₁.1).and (hopen 1 _ hK'.isOpen_compl fun ⟨t, ht, h⟩ => hq t ht h)).and
      (eventually_all.2 fun j => (hlt _ _ (hθ j).2).and (hopen j _ hB.isOpen_compl (hBq j))))
    obtain ⟨η, hη, h⟩ :=
      (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hall.filter_mono nhdsWithin_le_nhds)
    exact ⟨η, hη, fun τ hτ => ⟨(h hτ).1.1, (h hτ).1.2, (h hτ).2⟩⟩
  obtain ⟨γ, τ, f, c₀, hγ, hinj, hsm, hτ, hmeet, hmem, hf, hfc, hfv⟩ :=
    exists_curve_of_sides (hF.image φ.continuous) (hG.image φ.continuous) hw hv
      (fun j => (map_ne_zero_iff _ φ.injective).2 (A.velocity_ne_zero _ _))
      (by rw [hw0, hw0]; exact φ.injective.ne hne)
      (by
        rw [← image_inter φ.injective]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨j, rfl⟩ := hFG hx
        exact ⟨j, hw0 j⟩) hwF hwG hη
  obtain ⟨c, hc, hper, hcd, hcinj, hcr⟩ := exists_regular_param hγ hinj hsm
  have hcγ : ∀ s, c s ∈ range γ := fun s => hcr ▸ mem_range_self s
  have hin : ∀ j, θ j + τ j ∈ Ioo 0 (A.len (d j)) := fun j =>
    ⟨add_pos (hθ j).1 (hτ j).1, ((hηb _ (hτ j)).2.2 j).1⟩
  have hmeet' : ∀ x ∈ F ∪ G, φ x ∈ range γ → ∃ j, x = A.point (d j) (θ j + τ j) := by
    intro x hx hxγ
    obtain ⟨h1, h2⟩ := hmeet _ hxγ
    obtain ⟨j, hj⟩ :=
      h2 (mem_image_of_mem φ (hx.resolve_left fun h => h1 (mem_image_of_mem φ h)))
    exact ⟨j, φ.injective hj⟩
  -- the diagram crosses the curve
  have hcross : ∀ i s t, φ (D i s) = c t →
      D i s ∉ D.crossings ∧ LinearIndependent ℝ ![φ (deriv (D i) s), deriv c t] := by
    intro i s t h
    obtain ⟨j, hj⟩ := hmeet' _ (hD (mem_iUnion.2 ⟨i, s, rfl⟩)) (h ▸ hcγ t)
    have hsame := A.simple (d j) _ (hin j) i s hj
    refine ⟨hj ▸ Arcs.point_notMem_crossings (hin j), ?_⟩
    have h1 : fderiv ℝ f (c t) (φ (deriv (D i) s)) ≠ 0 := fun h0 => hfv j (by
      have e : v j (τ j) = A.dir (d j) • φ (deriv (D i) s) := by
        rw [D.deriv_eq_of_sameParam hsame]
        exact map_smul φ _ _
      rw [e, map_smul, show w j (τ j) = c t from (congrArg φ hj).symm.trans h, h0, smul_zero])
    have h2 : fderiv ℝ f (c t) (deriv c t) = 0 := by
      have h3 := (hf.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t
        (hc.differentiable (by simp) t).hasDerivAt
      rw [show f ∘ c = fun _ => c₀ from funext fun s => hfc _ (hcγ s)] at h3
      exact h3.unique (hasDerivAt_const t c₀)
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h3 := congrArg (fderiv ℝ f (c t)) hab
    simp only [map_add, map_smul, h2, smul_zero, add_zero, map_zero, smul_eq_zero, h1,
      or_false] at h3
    refine ⟨h3, ?_⟩
    simpa [h3, hcd t] using hab
  -- it crosses the curve at both points
  obtain ⟨s, hs⟩ := hcr.symm ▸ hmem
  have hmem1 : φ (A.point (d 1) (θ 1 + τ 1)) ∈ range γ := by
    set t₀ := A.start (d 0) + A.dir (d 0) * (θ 0 + τ 0)
    have hu : ∀ t, HasDerivAt (fun t => φ (D (A.comp (d 0)) t))
        (φ (deriv (D (A.comp (d 0))) t)) t := fun t =>
      φ.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
        ((D.contDiff _).differentiable (by simp) t).hasDerivAt
    obtain ⟨t', ht', h⟩ := exists_mem_Ioo_mem_range hγ hinj hsm hcγ
      (hc.differentiable (by simp) s) (fun t => (hu t).differentiableAt) Real.two_pi_pos
      (fun t => congrArg φ (D.periodic _ t)) (t := t₀) hs.symm
      (by rw [(hu t₀).deriv]; exact (hcross _ _ _ hs.symm).2)
    obtain ⟨j, hj⟩ := hmeet' _ (hD (mem_iUnion.2 ⟨_, t', rfl⟩)) h
    fin_cases j
    · exfalso
      obtain ⟨-, k, hk⟩ := A.simple (d 0) _ (hin 0) _ _ hj
      have hk' : t' - t₀ = k * (2 * Real.pi) := hk
      have h0 : (0 : ℝ) < k := by
        by_contra! h0
        linarith [ht'.1, mul_nonpos_of_nonpos_of_nonneg h0 Real.two_pi_pos.le]
      have h1 : (1 : ℝ) ≤ k := mod_cast Int.add_one_le_iff.2 (Int.cast_pos.1 h0)
      linarith [ht'.2, le_mul_of_one_le_left Real.two_pi_pos.le h1]
    · exact hj ▸ h
  -- two crossings on different sides
  have hfree : ∀ t ∈ Icc 0 t₁, t ≠ θ 0 + τ 0 → φ (A.point (d 0) t) ∉ range γ := by
    intro t ht hne h
    obtain ⟨j, hj⟩ := hmeet' _ (hD (mem_iUnion.2 ⟨_, _, rfl⟩)) h
    fin_cases j
    · rcases Arcs.eq_or_eq_edge_of_point (hin 0) ⟨ht.1, ht.2.trans ht₁.2.le⟩ hj with ⟨-, h⟩ | ⟨h, -⟩
      exacts [hne h, P.edge_ne _ h.symm]
    · exact (hηb _ (hτ 1)).2.1 ⟨t, ht, hj⟩
  have hfreeB : ∀ x ∈ B, φ x ∉ range γ := fun x hx h => by
    obtain ⟨j, rfl⟩ := hmeet' x (hBG hx) h
    exact ((hηb _ (hτ j)).2.2 j).2 hx
  have hsides : ¬ (φ (A.point (d 0) 0) ∈ Jordan.inside (range γ) ↔
      φ b ∈ Jordan.inside (range γ)) := by
    have hu : ∀ t, HasDerivAt (fun t => φ (A.point (d 0) t)) (φ (A.velocity (d 0) t)) t := fun t =>
      φ.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t (A.hasDerivAt_point (d 0) t)
    have huc : Continuous fun t => φ (A.point (d 0) t) :=
      φ.continuous.comp (A.continuous_point (d 0))
    have hli : LinearIndependent ℝ
        ![deriv (fun t => φ (A.point (d 0) t)) (θ 0 + τ 0), deriv c s] := by
      rw [(hu _).deriv, Arcs.velocity, map_smul]
      have := (hcross _ _ _ hs.symm).2
      rw [LinearIndependent.pair_iff] at this ⊢
      intro a b hab
      obtain ⟨h1, h2⟩ := this (a * A.dir (d 0)) b (by rwa [mul_smul])
      exact ⟨(mul_eq_zero.1 h1).resolve_right (A.dir_ne_zero _), h2⟩
    have ht₀ := (hηb _ (hτ 0)).1
    obtain ⟨δ, ⟨-, -, hδ⟩, h0, h1⟩ := ((eventually_change_sides hγ hinj hsm hcγ
      (hc.differentiable (by simp) s) (hu _).differentiableAt hs.symm hli).and
      (Ioo_mem_nhdsGT (lt_min (hin 0).1 (sub_pos.2 ht₀)))).exists
    rw [lt_min_iff] at h1
    have e1 := mem_inside_iff (J := range γ)
      (S := (fun t => φ (A.point (d 0) t)) '' Icc 0 (θ 0 + τ 0 - δ))
      (isPreconnected_Icc.image _ huc.continuousOn) (by
        rw [disjoint_left]
        rintro _ ⟨t, ht, rfl⟩
        exact hfree t ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2]))
      (mem_image_of_mem _ (left_mem_Icc.2 (by linarith [h1.1])))
      (mem_image_of_mem _ (right_mem_Icc.2 (by linarith [h1.1])))
    have e2 := mem_inside_iff (J := range γ)
      (S := (fun t => φ (A.point (d 0) t)) '' Icc (θ 0 + τ 0 + δ) t₁ ∪ φ '' B)
      (IsPreconnected.union (φ (A.point (d 0) t₁))
        (mem_image_of_mem _ (right_mem_Icc.2 (by linarith [h1.2]))) (mem_image_of_mem φ hB₁)
        (isPreconnected_Icc.image _ huc.continuousOn) (hBc.image _ φ.continuous.continuousOn)) (by
        rw [disjoint_left]
        rintro _ (⟨t, ht, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact hfree t ⟨by linarith [ht.1, (hin 0).1], ht.2⟩ (by linarith [ht.1])
        · exact hfreeB x hx)
      (.inl (mem_image_of_mem _ (left_mem_Icc.2 (by linarith [h1.2]))))
      (.inr (mem_image_of_mem φ hb))
    exact fun h => hδ (e1.symm.trans (h.trans e2.symm))
  -- the curve in the Euclidean plane
  have hC : ∀ t, HasDerivAt (fun t => φ.symm (c t)) (φ.symm (deriv c t)) t := fun t =>
    φ.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by simp) t).hasDerivAt
  let C := simpleClosed (fun t => φ.symm (c t)) (φ.symm.contDiff.comp hc)
    (fun t => congrArg φ.symm (hper t))
    (fun t => by rw [(hC t).deriv]; exact (map_ne_zero_iff _ φ.symm.injective).2 (hcd t))
    fun s t h => hcinj s t (φ.symm.injective h)
  have hrange : ∀ x, x ∈ range (C 0) ↔ φ x ∈ range γ := fun x => by
    rw [← hcr]
    exact exists_congr fun t => φ.symm_apply_eq
  refine ⟨C, crossings_simpleClosed .., ?_, fun i s t h => ?_, fun x hx h => ?_⟩
  · rw [ncard_eq_two]
    refine ⟨A.point (d 0) (θ 0 + τ 0), A.point (d 1) (θ 1 + τ 1), fun h => ?_, ?_⟩
    · exact (hηb _ (hτ 1)).2.1 ⟨_, ⟨(hin 0).1.le, (hηb _ (hτ 0)).1.le⟩, h⟩
    · refine Subset.antisymm (fun x hx => ?_) ?_
      · obtain ⟨j, hj⟩ := hmeet' x (hD hx.1) ((hrange x).1 hx.2)
        fin_cases j
        exacts [.inl hj, .inr hj]
      · rintro _ (rfl | rfl)
        · exact ⟨mem_iUnion.2 ⟨_, _, rfl⟩, (hrange _).2 hmem⟩
        · exact ⟨mem_iUnion.2 ⟨_, _, rfl⟩, (hrange _).2 hmem1⟩
  · obtain ⟨h1, h2⟩ := hcross i s t (by rw [h]; exact φ.apply_symm_apply _)
    refine ⟨h1, ?_⟩
    rw [show deriv (C 0) t = φ.symm (deriv c t) from (hC t).deriv]
    rw [LinearIndependent.pair_iff] at h2 ⊢
    intro a b hab
    refine h2 a b ?_
    simpa using congrArg φ hab
  · have hcomp : ∀ y, y ∈ connectedComponentIn (range (C 0))ᶜ x ↔
        φ y ∈ connectedComponentIn (range γ)ᶜ (φ x) := fun y => by
      have e : φ.toHomeomorph '' (range (C 0))ᶜ = (range γ)ᶜ := by
        ext z
        refine ⟨?_, fun hz => ⟨φ.symm z, fun h => hz ?_, φ.apply_symm_apply z⟩⟩
        · rintro ⟨y, hy, rfl⟩ h
          exact hy ((hrange y).2 h)
        · have := (hrange _).1 h
          rwa [φ.apply_symm_apply] at this
      have := φ.toHomeomorph.image_connectedComponentIn (s := (range (C 0))ᶜ) hx
      rw [e] at this
      change φ '' _ = connectedComponentIn (range γ)ᶜ (φ x) at this
      rw [← this, φ.injective.mem_set_image]
    have ha := A.point_zero_mem (d 0)
    have haγ : φ (A.point (d 0) 0) ∉ range γ :=
      hfree 0 ⟨le_rfl, (hin 0).1.le.trans (hηb _ (hτ 0)).1.le⟩ (hin 0).1.ne
    rw [disjoint_left] at h
    rcases Jordan.connectedComponentIn_compl_range hγ hinj fun h => hx ((hrange x).2 h)
      with he | he
    · refine hsides (iff_of_false (fun h' => h ((hcomp _).2 (he ▸ h')) ha) fun h' =>
        h ((hcomp _).2 (he ▸ h')) hbc)
    · refine hsides (iff_of_true ?_ ?_)
      · exact (Jordan.mem_inside_or_mem_outside haγ).resolve_right fun h' =>
          h ((hcomp _).2 (he ▸ h')) ha
      · exact (Jordan.mem_inside_or_mem_outside (hfreeB b hb)).resolve_right fun h' =>
          h ((hcomp _).2 (he ▸ h')) hbc

end FurtherNotions.PrimeDiagram
