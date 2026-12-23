/-
The class of crossings under isotopies fixing the boundary and under stabilisations in a ball.
-/
import Canon.Lemmas.Sutured.Diffeomorphism.PushedClass
import Canon.Lemmas.Sutured.DiagramPushforward
import Canon.Lemmas.Sutured.GeneratorSpinc.ExistsUnique
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic
import Canon.Lemmas.Sutured.Moves.Joined

/-!
# Classes of crossings along elementary changes

An isotopy of the manifold that fixes the boundary carries a compatible field to a homologous
one, so a pushed diagram gives the moved crossings the old class.  If the fields of two diagrams
agree outside a ball that misses the trajectories through some crossings of the first, and the
second has one more crossing whose trajectory lies inside the ball, then the crossings with the
new one have the old class.

## Main results

* `FarFloer.Sutured.areHomologousFields_pushField`: the carried field.
* `FarFloer.Sutured.hasClassAt_pushforward`: the pushed diagram.
* `FarFloer.Sutured.hasClassAt_insert_of_eq_off_ball`: one more crossing inside a ball.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Sutured Manifold

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured.BalancedDiagram (IsInteriorBall AgreeOutside)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}


/-- A diffeomorphism that fixes the boundary carries boundary vectors to boundary vectors. -/
theorem isBoundaryVector_mfderiv (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hfix : ∀ q ∈ (𝓡∂ 3).boundary M, φ q = q) {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    {u : TangentSpace (𝓡∂ 3) q} (hu : γ.IsBoundaryVector q u) :
    γ.IsBoundaryVector q (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q u) := by
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) φ q := φ.mdifferentiable (by simp) q
  have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q) :=
    (φ.mfderivToContinuousLinearEquiv (by simp) q).bijective
  have hout : ∀ w : TangentSpace (𝓡∂ 3) q, IsOutwardPointing (𝓡∂ 3) q w →
      IsOutwardPointing (𝓡∂ 3) q (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q w) := fun w hw => by
    have h := IsOutwardPointing.map_mfderiv hd hbij ((hfix q hq).symm ▸ hq) hw
    rwa [hfix q hq] at h
  refine ⟨fun h => hout u (hu.1 h), fun h => ?_, fun i z t ht hc => ?_⟩
  · have h2 := hout _ (hu.2.1 h)
    rw [(mfderiv (𝓡∂ 3) (𝓡∂ 3) φ q).map_neg] at h2
    exact h2
  · obtain ⟨k, hk, huk⟩ := hu.2.2 i z t ht hc
    refine ⟨k, hk, ?_⟩
    set c : ℝ → M := fun s => γ.collar i (z, s) with hcdef
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t :=
      ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable
        (by simp) t
    have hfc : (φ : M → M) ∘ c = c :=
      funext fun s => hfix _ (γ.collar_subset i (mem_range_self (z, s)))
    have h := mfderiv_comp_apply (f := c) (g := φ) t (hc ▸ hd) hcd (1 : ℝ)
    rw [hfc] at h
    subst hc
    exact (congrArg (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (c t)) huk).trans
      ((map_smul _ _ _).trans (congrArg (k • ·) h.symm))

/-- The images of a compatible field along an isotopy that fixes the boundary are compatible and
homologous to it. -/
theorem areHomologousFields_pushField (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => H a.1 a.2)
    (h0 : ∀ q, H 0 q = q) (hbd : ∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q)
    {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hv : γ.IsBoundaryCompatible v) :
    γ.IsBoundaryCompatible (pushField (𝓡∂ 3) (𝓡∂ 3) (H 1) v) ∧
      γ.AreHomologousFields v (pushField (𝓡∂ 3) (𝓡∂ 3) (H 1) v) := by
  -- the inverses form a continuous family
  set cl : ℝ → ℝ := fun σ => (projIcc (0 : ℝ) 1 zero_le_one σ : ℝ) with hcldef
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  let Ψ : Icc (0 : ℝ) 1 × M ≃ Icc (0 : ℝ) 1 × M :=
    { toFun := fun a => (a.1, H a.1 a.2)
      invFun := fun a => (a.1, (H a.1).symm a.2)
      left_inv := fun a => Prod.ext rfl ((H a.1).symm_apply_apply a.2)
      right_inv := fun a => Prod.ext rfl ((H a.1).apply_symm_apply a.2) }
  have hΨ : Continuous Ψ.symm :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := Ψ)
      (continuous_fst.prodMk (hH.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  have hinv : Continuous fun a : ℝ × M => (H (cl a.1)).symm a.2 :=
    continuous_snd.comp (hΨ.comp
      ((Continuous.comp (g := projIcc (0 : ℝ) 1 zero_le_one) continuous_projIcc
        continuous_fst).prodMk continuous_snd))
  let F : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q := fun σ =>
    pushField (𝓡∂ 3) (𝓡∂ 3) (H (cl σ)) v
  have hF : Continuous fun a : ℝ × M => (⟨a.2, F a.1 a.2⟩ : TangentBundle (𝓡∂ 3) M) := by
    refine ((BalancedDiagram.continuous_tangent_family H hH hv.1).comp
      ((hcl.comp continuous_fst).prodMk hinv)).congr fun a => ?_
    have ha : H (cl a.1) ((H (cl a.1)).symm a.2) = a.2 := (H (cl a.1)).apply_symm_apply a.2
    have key : ∀ y, H (cl a.1) ((H (cl a.1)).symm a.2) = y →
        (⟨H (cl a.1) ((H (cl a.1)).symm a.2), mfderiv (𝓡∂ 3) (𝓡∂ 3) (H (cl a.1))
          ((H (cl a.1)).symm a.2) (v ((H (cl a.1)).symm a.2))⟩ : TangentBundle (𝓡∂ 3) M) =
          ⟨y, F a.1 y⟩ := by
      rintro _ rfl
      exact congrArg (Bundle.TotalSpace.mk _) (pushField_diffeo_apply (H (cl a.1)) v _).symm
    exact key _ ha
  have hgood : ∀ σ q, F σ q ≠ 0 ∧ γ.IsBoundaryVector q (F σ q) := fun σ q => by
    refine ⟨fun h => ?_, ?_⟩
    · rw [← (H (cl σ)).apply_symm_apply q] at h
      exact hv.2.1 _ ((pushField_diffeo_eq_zero_iff (H (cl σ)) _).1 h)
    · by_cases hq : q ∈ (𝓡∂ 3).boundary M
      · exact (congrArg (γ.IsBoundaryVector q)
          (pushField_eq_of_mem_boundary (H (cl σ)) (hbd _) (w := v) hq)).mpr
          (isBoundaryVector_mfderiv _ (hbd _) hq (hv.2.2.1 q))
      · rw [← mem_compl_iff, ModelWithCorners.compl_boundary] at hq
        exact SuturedManifold.isBoundaryVector_of_isInteriorPoint hq _
  have e0 : F 0 = v := by
    funext q
    have h1 : cl 0 = 0 := by simp [cl]
    have h := pushField_diffeo_apply (H (cl 0)) v q
    have hid : (H (cl 0) : M → M) = id := funext fun y => by rw [h1]; exact h0 y
    rw [hid, mfderiv_id] at h
    show pushField (𝓡∂ 3) (𝓡∂ 3) (H (cl 0) : M → M) v q = v q
    rw [hid]
    exact h
  have e1 : F 1 = pushField (𝓡∂ 3) (𝓡∂ 3) (H 1) v := by simp [F, cl]
  have h := SuturedManifold.areHomologousFields_of_homotopy (γ := γ) F hF fun t _ q => hgood t q
  refine ⟨e1 ▸ ⟨hF.comp (continuous_const.prodMk continuous_id), fun q => (hgood 1 q).1,
    fun q => (hgood 1 q).2, hv.2.2.2⟩, ?_⟩
  rwa [e0, e1] at h

/-- **A pushed diagram keeps the classes.**  The moved crossings have the class of the old ones. -/
theorem hasClassAt_pushforward {D : BalancedDiagram γ} (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun a : ℝ × M => H a.1 a.2)
    (h0 : ∀ q, H 0 q = q) (hbd : ∀ τ, ∀ q ∈ (𝓡∂ 3).boundary M, H τ q = q)
    {P : Set M} {s : γ.Spinc} (hs : D.HasClassAt P s) :
    (D.pushforward (H 1) (hbd 1) (BalancedDiagram.preserves_of_isotopy H hH h0)).HasClassAt
      (H 1 '' P) s := by
  obtain ⟨x, p₀, hp₀, rfl, p, B, c, hp, hB, hd, hc, v, hv, hvB, rfl⟩ := hs
  obtain ⟨hv', hhom⟩ := areHomologousFields_pushField H hH h0 hbd hv
  refine ⟨x, p₀, hp₀, range_comp (H 1) (D.inclusion ∘ p₀), p, fun k => H 1 '' B k,
    fun k => H 1 ∘ c k, hp, fun k => BalancedDiagram.isInteriorBall_image _ (hB k),
    fun k l hkl => disjoint_image_of_injective (injective_diffeo_coe (H 1)) (hd hkl),
    fun k => ⟨?_, congrArg (H 1) (hc k).2.1, ?_⟩, _, hv', fun q hq => ?_,
    ((SuturedManifold.Spinc.mk_eq_mk_iff hv hv').2 hhom).symm⟩
  · exact isMIntegralCurve_iff_isMIntegralCurveOn.2
      (isMIntegralCurveOn_pushField (H 1) ((hc k).1.isMIntegralCurveOn univ))
  · show closure (range (H 1 ∘ c k)) ⊆ interior (H 1 '' B k)
    rw [range_comp]
    exact (((H 1).toHomeomorph.image_closure (range (c k))).symm.subset.trans
      (image_mono (hc k).2.2)).trans ((H 1).toHomeomorph.image_interior (B k)).subset
  · obtain ⟨y, rfl⟩ := surjective_diffeo_coe (H 1) q
    show pushField _ _ (H 1) v (H 1 y) = pushField _ _ (H 1) D.field (H 1 y)
    rw [pushField_diffeo_apply, pushField_diffeo_apply, hvB y fun h => hq ?_]
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨k, mem_image_of_mem _ hk⟩

/-- **One more crossing inside a ball.**  Let the fields of `D` and `D'` agree outside a ball `B`
that the trajectories of `D` through the crossings `P` avoid, and let the trajectory of `D'`
through `q` stay inside `B`.  If the points `insert q P` are the crossings of a generator of `D'`,
of one circle pair more, they have the class of `P`. -/
theorem hasClassAt_insert_of_eq_off_ball {D D' : BalancedDiagram γ} (hsize : D'.size = D.size + 1)
    {B : Set M} (hB : IsInteriorBall B) (hfield : ∀ y ∉ B, D'.field y = D.field y)
    {P : Set M} {s : γ.Spinc} (hs : D.HasClassAt P s)
    (havoid : ∀ u : ℝ → M, IsMIntegralCurve u D.field → u 0 ∈ P →
      Disjoint (closure (range u)) B)
    {q : M} {u : ℝ → M} (hu : IsMIntegralCurve u D'.field) (hu0 : u 0 = q)
    (huB : closure (range u) ⊆ interior B) {x' : D'.Generator} {p' : Fin D'.size → D'.Surface}
    (hp' : SymmetricProductSpace.mk p' = (x' : D'.SymProduct))
    (hP' : range (D'.inclusion ∘ p') = insert q P) :
    D'.HasClassAt (insert q P) s := by
  classical
  obtain ⟨x, p₀, hp₀, rfl, hxs⟩ := hs
  obtain ⟨σ, τ, hσ, hτ, -⟩ := D.exists_perm_mem_circles hp₀
  choose c hc hc0 _ _ _ _ _ using fun k => D.exists_trajectory (hσ k) (hτ k)
  have hcB : ∀ k, Disjoint (closure (range (c k))) B := fun k =>
    havoid _ (hc k) ((hc0 k).symm ▸ mem_range_self k)
  have hBc : IsClosed B := hB.isClosed
  obtain ⟨B₀, hB₀, hB₀c, hB₀d, v, hv, hvB⟩ := D.exists_balls_of_generator hp₀ hc hc0
    (N := fun _ => Bᶜ) (fun _ => hBc.isOpen_compl) fun k =>
      subset_compl_iff_disjoint_right.2 (hcB k)
  have hsv : s = SuturedManifold.Spinc.mk γ v hv := (D.existsUnique_isGeneratorSpinc x).unique hxs
    ⟨p₀, B₀, c, hp₀, hB₀, hB₀d, fun k => ⟨hc k, hc0 k, (hB₀c k).2⟩, v, hv, hvB, rfl⟩
  -- the old trajectories are those of the new field
  have hc' : ∀ k, IsMIntegralCurve (c k) D'.field := fun k t => by
    rw [hfield _ (disjoint_left.1 (hcB k) (subset_closure (mem_range_self t)))]
    exact hc k t
  -- every new crossing is an old one or the new one
  have hmem : ∀ k, ∃ j : Option (Fin D.size),
      D'.inclusion (p' k) = j.elim q (D.inclusion ∘ p₀) := fun k => by
    obtain h | ⟨j, hj⟩ := hP'.subset (mem_range_self k)
    exacts [⟨none, h⟩, ⟨some j, hj.symm⟩]
  choose j hj using hmem
  have hjs : Surjective j := fun i => by
    have hi : i.elim q (D.inclusion ∘ p₀) ∈ range (D'.inclusion ∘ p') := by
      rw [hP']
      cases i with
      | none => exact mem_insert _ _
      | some i => exact mem_insert_of_mem _ (mem_range_self i)
    obtain ⟨k, hk⟩ := hi
    refine ⟨k, ?_⟩
    have h : (j k).elim q (D.inclusion ∘ p₀) = i.elim q (D.inclusion ∘ p₀) := (hj k).symm.trans hk
    have hq : ∀ i, D.inclusion (p₀ i) ≠ q := fun i e => disjoint_left.1 (hcB i)
      (subset_closure ⟨0, hc0 i⟩) (e ▸ hu0 ▸ interior_subset (huB (subset_closure ⟨0, rfl⟩)))
    cases hjk : j k with
    | none => cases i with
      | none => rfl
      | some i => rw [hjk] at h; exact absurd h.symm (hq i)
    | some l => cases i with
      | none => rw [hjk] at h; exact absurd h (hq l)
      | some i =>
        rw [hjk] at h
        by_contra hne
        refine disjoint_left.1 (hB₀d fun e : l = i => hne (congrArg some e))
          (interior_subset ((hB₀c l).2 (subset_closure ⟨0, hc0 l⟩)))
          (interior_subset ((hB₀c i).2 (subset_closure ⟨0, ?_⟩)))
        exact (hc0 i).trans h.symm
  have hji : Injective j :=
    (Fintype.bijective_iff_surjective_and_card j).2 ⟨hjs, by simp [hsize]⟩ |>.1
  let B' : Option (Fin D.size) → Set M := fun i => i.elim B B₀
  let c' : Option (Fin D.size) → ℝ → M := fun i => i.elim u c
  have hB' : ∀ i, IsInteriorBall (B' i) := fun i => by cases i <;> [exact hB; exact hB₀ _]
  have hd' : Pairwise fun a b => Disjoint (B' a) (B' b) := by
    rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · exact (subset_compl_iff_disjoint_left.1 (hB₀c b).1)
    · exact (subset_compl_iff_disjoint_right.1 (hB₀c a).1)
    · exact hB₀d fun e => hab (congrArg some e)
  have hcurve : ∀ i, IsMIntegralCurve (c' i) D'.field ∧
      c' i 0 = i.elim q (D.inclusion ∘ p₀) ∧ closure (range (c' i)) ⊆ interior (B' i) := by
    rintro (_ | i)
    exacts [⟨hu, hu0, huB⟩, ⟨hc' i, hc0 i, (hB₀c i).2⟩]
  obtain ⟨B₁, hB₁, hB₁c, hB₁d, v', hv', hv'B⟩ := D'.exists_balls_of_generator hp'
    (c := fun k => c' (j k)) (fun k => (hcurve _).1) (fun k => (hcurve _).2.1.trans (hj k).symm)
    (N := fun k => interior (B' (j k))) (fun _ => isOpen_interior) fun k => (hcurve _).2.2
  have hhom : γ.AreHomologousFields v' v :=
    SuturedManifold.areHomologousFields_of_agreeOutside hv' hv hB' hd' fun y hy => by
      rw [hv'B y fun h => ?_, hfield y fun h => hy (mem_iUnion.2 ⟨none, h⟩),
        hvB y fun h => ?_]
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact hy (mem_iUnion.2 ⟨some k, hk⟩)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact hy (mem_iUnion.2 ⟨j k, interior_subset ((hB₁c k).1 hk)⟩)
  refine ⟨x', p', hp', hP', p', B₁, fun k => c' (j k), hp', hB₁, hB₁d,
    fun k => ⟨(hcurve _).1, (hcurve _).2.1.trans (hj k).symm, (hB₁c k).2⟩, v', hv', hv'B, ?_⟩
  rw [hsv]
  exact (SuturedManifold.Spinc.mk_eq_mk_iff hv' hv).2 hhom

end FarFloer.Sutured

end
