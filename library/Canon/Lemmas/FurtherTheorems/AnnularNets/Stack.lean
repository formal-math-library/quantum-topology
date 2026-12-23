import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscMove
import Canon.Lemmas.FurtherTheorems.AnnularNets.Columns

/-!
# The rows of a stack of nets

The squeezing of the annulus to its upper half and to its lower half are piecewise-linear
automorphisms of the cylinder. So the values of a stack of two nets in the columns of these halves
are the values of the two nets in the columns of the annulus.

## Main results

* `FurtherTheorems.AnnularNets.exists_heightAut`: changes of the height.
* `FurtherTheorems.AnnularNets.IsStack.upper`, `IsStack.lower`: the two rows.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets

universe v u

/-- A change of the height that is one of two increasing affine functions near every point. -/
theorem isPositivelyPL_of_height {φ : Cylinder → Cylinder} (hc : Continuous φ)
    (h1 : ∀ x, (φ x).1 = x.1) {α β : ℝ} (hα : 0 < α)
    (h2 : ∀ x, height (φ x) = height x ∨ height (φ x) = α * height x + β) :
    IsPositivelyPL orientation φ := by
  classical
  intro e he e' he' x hx hx'
  replace he : ∀ p ∈ e.source, proj (e p) = p := he
  replace he' : ∀ p ∈ e'.source, proj (e' p) = p := he'
  have hO : ∀ᶠ x' in 𝓝 x, x' ∈ e.source ∧ φ x' ∈ e'.source :=
    (e.open_source.eventually_mem hx).and
      (hc.continuousAt.eventually (e'.open_source.eventually_mem hx'))
  let m : Cylinder → ℝ := fun x' => (e' (φ x')).re - (e x').re
  have hm : ContinuousAt m x :=
    (Complex.continuous_re.continuousAt.comp
      ((e'.continuousAt hx').comp (f := φ) hc.continuousAt)).sub
        (Complex.continuous_re.continuousAt.comp (e.continuousAt hx))
  have hint : ∀ x', x' ∈ e.source → φ x' ∈ e'.source → ∃ n : ℤ, m x' = n := fun x' h h' => by
    have key : proj ⟨(e' (φ x')).re, 0⟩ = proj ⟨(e x').re, 0⟩ := by
      refine Prod.ext ?_ rfl
      exact (congrArg Prod.fst (he' _ h')).trans ((h1 x').trans (congrArg Prod.fst (he _ h)).symm)
    exact (proj_eq_iff.1 key).1
  obtain ⟨n, hn⟩ := hint x hx hx'
  refine ⟨{translation (m x), (stretchIm α β).comp (translation (m x))}, fun a ha => ?_, ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · simp [translation]
    · rw [Finset.mem_singleton.1 ha, det_eq_cross]
      simpa [stretchIm, translation, cross] using hα
  · filter_upwards [hO, hm.eventually (Metric.ball_mem_nhds _ one_pos)] with x' hx' hball
    obtain ⟨n', hn'⟩ := hint x' hx'.1 hx'.2
    rw [hn, hn', Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one,
      Int.cast_lt] at hball
    have hre : (e' (φ x')).re = (e x').re + m x := by
      rw [hn, ← sub_eq_zero.1 (Int.abs_lt_one_iff.1 hball), ← hn']
      ring
    have him : (e' (φ x')).im = height (φ x') := congrArg height (he' _ hx'.2)
    have him' : (e x').im = height x' := congrArg height (he _ hx'.1)
    rcases h2 x' with h | h
    · refine ⟨_, Finset.mem_insert_self _ _, Complex.ext ?_ ?_⟩
      · simp [translation_apply, hre]
      · simp [translation_apply, him, him', h]
    · refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Complex.ext ?_ ?_⟩
      · simp [translation_apply, stretchIm_apply, hre]
      · simp [translation_apply, stretchIm_apply, him, him', h]
        ring

/-- **Changes of the height** are automorphisms of the cylinder. -/
theorem exists_heightAut {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ x, f (g x) = x) {α β : ℝ} (hα : 0 < α)
    (h : ∀ x, f x = x ∨ f x = α * x + β) :
    ∃ φ : Cylinder ≃ₜ Cylinder, IsSurfaceAut orientation φ ∧ ⇑φ = fun x => (x.1, f x.2) := by
  let φ : Cylinder ≃ₜ Cylinder :=
    { toFun := fun x => (x.1, f x.2)
      invFun := fun x => (x.1, g x.2)
      left_inv := fun x => Prod.ext rfl (hgf x.2)
      right_inv := fun x => Prod.ext rfl (hfg x.2)
      continuous_toFun := continuous_fst.prodMk (hf.comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk (hg.comp continuous_snd) }
  refine ⟨φ, isSurfaceAut_of_isPositivelyPL (isPositivelyPL_of_height φ.continuous (fun _ => rfl)
    hα fun x => h x.2) (isPositivelyPL_of_height φ.symm.continuous (fun _ => rfl)
      (α := α⁻¹) (β := -(α⁻¹ * β)) (inv_pos.2 hα) fun x => ?_), rfl⟩
  change g x.2 = x.2 ∨ g x.2 = α⁻¹ * x.2 + -(α⁻¹ * β)
  rcases h (g x.2) with h | h <;> rw [hfg] at h
  · exact .inl h.symm
  · refine .inr ?_
    conv_rhs => rw [h]
    field_simp
    ring

theorem exists_up : ∃ φ : Cylinder ≃ₜ Cylinder, IsSurfaceAut orientation φ ∧ ⇑φ = up := by
  refine exists_heightAut (f := fun x => max x ((x + 1) / 2)) (g := fun x => min x (2 * x - 1))
    (by fun_prop) (by fun_prop) (fun x => ?_) (fun x => ?_) (α := 1 / 2) (β := 1 / 2) (by norm_num)
    fun x => (max_choice x ((x + 1) / 2)).imp_right fun h => h.trans (by ring)
  · rcases le_total x 1 with h | h
    · simp only [max_eq_right (show x ≤ (x + 1) / 2 by linarith)]
      rw [min_eq_right (by linarith)]
      ring
    · simp only [max_eq_left (show (x + 1) / 2 ≤ x by linarith)]
      exact min_eq_left (by linarith)
  · rcases le_total x 1 with h | h
    · simp only [min_eq_right (show 2 * x - 1 ≤ x by linarith)]
      rw [max_eq_right (by linarith)]
      ring
    · simp only [min_eq_left (show x ≤ 2 * x - 1 by linarith)]
      exact max_eq_left (by linarith)

theorem exists_down : ∃ φ : Cylinder ≃ₜ Cylinder, IsSurfaceAut orientation φ ∧ ⇑φ = down := by
  refine exists_heightAut (f := fun x => min x (x / 2)) (g := fun x => max x (2 * x))
    (by fun_prop) (by fun_prop) (fun x => ?_) (fun x => ?_) (α := 1 / 2) (β := 0) (by norm_num)
    fun x => (min_choice x (x / 2)).imp_right fun h => h.trans (by ring)
  · rcases le_total 0 x with h | h
    · simp only [min_eq_right (show x / 2 ≤ x by linarith)]
      rw [max_eq_right (by linarith)]
      ring
    · simp only [min_eq_left (show x ≤ x / 2 by linarith)]
      exact max_eq_left (by linarith)
  · rcases le_total 0 x with h | h
    · simp only [max_eq_right (show x ≤ 2 * x by linarith)]
      rw [min_eq_right (by linarith)]
      ring
    · simp only [max_eq_left (show 2 * x ≤ x by linarith)]
      exact min_eq_left (by linarith)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A value of a square in a graph that agrees with the image of another one. -/
theorem isSquareValue_of_mapData {φ : Cylinder ≃ₜ Cylinder} (hφ : IsSurfaceAut orientation φ)
    (G G' : ColouredGraph C orientation (univ : Set Cylinder)) {K : Set Cylinder} (hK : IsClosed K)
    (ha : G'.AgreeOutside (mapData φ G.toGraphData) K) {h h' : ℂ → Cylinder}
    (he : EqOn (φ ∘ h) h' unitSquare) (hdis : Disjoint (h' '' unitSquare) K)
    {b r t l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}
    (H : IsSquareValue G.toGraphData h b r t l c) : IsSquareValue G'.toGraphData h' b r t l c := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H
  have H' : IsSquareValue (mapGraph hφ (mapsTo_univ φ univ) G).toGraphData h' b r t l c :=
    IsSquareValue.congr ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, HasValue.mapData φ.injective hv⟩ he
  exact H'.of_agreeOutside G' hK ⟨ha.2, ha.1⟩ hdis

variable [Preadditive C] {V₁ V₂ V₃ : CirclePoints C} {G₁ : Net V₁ V₂} {G₂ : Net V₂ V₃}
  {G : Net V₁ V₃}

/-- **The upper row of a stack.** -/
theorem IsStack.upper (H : IsStack G₁ G₂ G) {a b : ℝ} {w r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))} (hab : a < b)
    (hc : IsSquareValue G₁.toGraphData (patch a b 0 1) w r t l c) :
    IsSquareValue G.toGraphData (patch a b (1 / 2) 1) w r t l c := by
  obtain ⟨ε, hε, ha, -⟩ := H
  obtain ⟨φ, hφ, e⟩ := exists_up
  rw [← e] at ha
  refine isSquareValue_of_mapData hφ G₁.toColouredGraph G.toColouredGraph
    (isClosed_Iic.preimage continuous_snd) ha (fun z hz => ?_) (disjoint_left.2 ?_) hc
  · rw [Function.comp_apply, e, patch_apply, patch_apply]
    refine Prod.ext rfl ?_
    change max (0 + (1 - 0) * z.im) ((0 + (1 - 0) * z.im + 1) / 2) = 1 / 2 + (1 - 1 / 2) * z.im
    rw [max_eq_right (by linarith [hz.2.2])]
    ring
  · rintro _ ⟨z, hz, rfl⟩ h
    have h' := (rectMap_mem hab.le (by norm_num : (1 / 2 : ℝ) ≤ 1) hz).2.1
    exact absurd (h'.trans h) (by linarith)

/-- **The lower row of a stack.** -/
theorem IsStack.lower (H : IsStack G₁ G₂ G) {a b : ℝ} {w r t l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t ++ l)))} (hab : a < b)
    (hc : IsSquareValue G₂.toGraphData (patch a b 0 1) w r t l c) :
    IsSquareValue G.toGraphData (patch a b 0 (1 / 2)) w r t l c := by
  obtain ⟨ε, hε, -, ha⟩ := H
  obtain ⟨φ, hφ, e⟩ := exists_down
  rw [← e] at ha
  refine isSquareValue_of_mapData hφ G₂.toColouredGraph G.toColouredGraph
    (isClosed_Ici.preimage continuous_snd) ha (fun z hz => ?_) (disjoint_left.2 ?_) hc
  · rw [Function.comp_apply, e, patch_apply, patch_apply]
    refine Prod.ext rfl ?_
    change min (0 + (1 - 0) * z.im) ((0 + (1 - 0) * z.im) / 2) = 0 + (1 / 2 - 0) * z.im
    rw [min_eq_right (by linarith [hz.2.1])]
    ring
  · rintro _ ⟨z, hz, rfl⟩ h
    have h' := (rectMap_mem hab.le (by norm_num : (0 : ℝ) ≤ 1 / 2) hz).2.2
    exact absurd (h.trans h') (by linarith)

end FurtherTheorems.AnnularNets
