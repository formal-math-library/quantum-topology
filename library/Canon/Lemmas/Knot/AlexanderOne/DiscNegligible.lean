/-
A disc with null-homotopic meridian does not change the group of the complement.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.NullhomotopicMap
import Canon.Lemmas.Knot.AlexanderOne.SlabGroup
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removing a disc with null-homotopic meridian

Let `e` be a tube as in `Knot.AlexanderOne.compressedGroup`, with core disc `D`.  If the meridian
circle of `D` is null-homotopic in the complement `U` of `F ∪ D`, then the inclusion of `U` in the
complement of `F` induces an isomorphism of fundamental groups: the disc is negligible.

## Main results

* `FundamentalGroup.map_eq_one_of_nullhomotopic`
* `FundamentalGroup.bijective_map_val_of_nullhomotopic`
* `Knot.AlexanderOne.bijective_map_inclusion_of_meridian`
-/

open Set Metric Topology
open scoped unitInterval

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `X` is covered by open sets `U` and `V`, with `U` path connected, `V` simply connected and
a path connected common part whose inclusion in `U` is null-homotopic, then the inclusion of `U`
induces a bijection of fundamental groups. -/
theorem bijective_map_val_of_nullhomotopic {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hUc : IsPathConnected U) (hVs : IsSimplyConnected V)
    (hW : IsPathConnected (U ∩ V))
    (hnull : (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)).Nullhomotopic) (x : U) :
    Function.Bijective (map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) x) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hUc
  have : SimplyConnectedSpace V := hVs
  obtain ⟨w, hwU, hwV⟩ := hW.nonempty
  set i := map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) ⟨w, hwU⟩ with hi
  have hagree : ∀ c : FundamentalGroup ↥(U ∩ V) ⟨w, hwU, hwV⟩,
      map (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) _ c = 1 :=
    map_eq_one_of_nullhomotopic _ hnull _
  obtain ⟨h, ⟨hhU, hhV⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc
    hVs.isPathConnected hW hwU hwV (MonoidHom.id _) 1 hagree
  obtain ⟨h₀, -, huniq⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc
    hVs.isPathConnected hW hwU hwV i 1 fun c => (congrArg i (hagree c)).trans (map_one i)
  have e1 := huniq (i.comp h) ⟨by rw [MonoidHom.comp_assoc, ← hi, hhU, MonoidHom.comp_id],
    by rw [MonoidHom.comp_assoc, hhV, MonoidHom.comp_one]⟩
  have e2 := huniq (MonoidHom.id _) ⟨by rw [MonoidHom.id_comp, hi],
    MonoidHom.ext fun v => by rw [Subsingleton.elim v 1, map_one, map_one]⟩
  have hbw : Function.Bijective i := Function.bijective_iff_has_inverse.2
    ⟨h, fun a => DFunLike.congr_fun hhU a, fun b => DFunLike.congr_fun (e1.trans e2.symm) b⟩
  let γ := PathConnectedSpace.somePath (⟨w, hwU⟩ : U) x
  have hsq : (map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) x : _ → _) =
      fundamentalGroupMulEquivOfPath (γ.map continuous_subtype_val) ∘ i ∘
        (fundamentalGroupMulEquivOfPath γ).symm := by
    funext q
    obtain ⟨q, rfl⟩ := (fundamentalGroupMulEquivOfPath γ).surjective q
    simp only [Function.comp_apply, MulEquiv.symm_apply_apply]
    exact map_fundamentalGroupMulEquivOfPath _ γ q
  rw [hsq]
  exact (fundamentalGroupMulEquivOfPath _).bijective.comp
    (hbw.comp (fundamentalGroupMulEquivOfPath γ).symm.bijective)

end FundamentalGroup

namespace Knot.AlexanderOne

variable {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph
    (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) M)
  (hs : e.source = ball 0 2 ×ˢ univ ×ˢ univ) {F : Set M} (hF : IsClosed F)
  (hFe : e.target ∩ F = e '' (sphere 0 1 ×ˢ univ ×ˢ {0}))

include hs hF hFe in
/-- **A disc with null-homotopic meridian is negligible.**  If the complement `U` of `F` and the
core disc is path connected and open, and the meridian `z ↦ e (0, re z, im z)` of the disc is
null-homotopic in `U`, then `Fᶜ` is path connected and the inclusion of `U` in it induces a
bijection of fundamental groups. -/
theorem bijective_map_inclusion_of_meridian [T2Space M]
    (hUc : IsPathConnected (F ∪ e '' (closedBall 0 1 ×ˢ {0} ×ˢ {0}))ᶜ)
    (m : C(Circle, ((F ∪ e '' (closedBall 0 1 ×ˢ {0} ×ˢ {0}))ᶜ : Set M)))
    (hm : ∀ z : Circle, (m z : M) = e (0, (z : ℂ).re, (z : ℂ).im)) (hnull : m.Nullhomotopic) :
    IsPathConnected Fᶜ ∧ ∀ x : ((F ∪ e '' (closedBall 0 1 ×ˢ {0} ×ˢ {0}))ᶜ : Set M),
      Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion
        (compl_subset_compl.2 subset_union_left)) x) := by
  revert m
  set D := e '' (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ ({0} : Set ℝ) ×ˢ ({0} : Set ℝ))
      with hD
  set U := (F ∪ D)ᶜ with hU
  intro m hm hnull
  have hsrc : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ, p ∈ e.source ↔ p.1 ∈ ball 0 2 := fun p => by
      simp [hs]
  have hDs : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) ⊆
      e.source := fun p hp =>
    (hsrc p).2 (closedBall_subset_ball one_lt_two hp.1)
  have hDc : IsClosed D := ((isCompact_closedBall _ _).prod
    (isCompact_singleton.prod isCompact_singleton)).image_of_continuousOn
      (e.continuousOn.mono hDs) |>.isClosed
  have hUo : IsOpen U := (hF.union hDc).isOpen_compl
  set P : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := ball 0 1 ×ˢ univ with hP
  have hPs : P ⊆ e.source := fun p hp => (hsrc p).2 (ball_subset_ball one_le_two hp.1)
  set V := e '' P with hV
  have hVo : IsOpen V := e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_univ) hPs
  have hVs : IsSimplyConnected V := isSimplyConnected_image e hPs
    (isSimplyConnected_of_starConvex
      (((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).prod convex_univ).starConvex (x := (0, 0, 0))
        ⟨mem_ball_self one_pos, mem_univ _⟩) ⟨mem_ball_self one_pos, mem_univ _⟩)
  have hVF : ∀ p ∈ P, e p ∉ F := fun p hp h => by
    have h' : e p ∈ e.target ∩ F := ⟨e.map_source (hPs hp), h⟩
    rw [hFe] at h'
    obtain ⟨q, hq, he⟩ := h'
    have hqs : q ∈ e.source :=
      (hsrc q).2 (sphere_subset_closedBall.trans (closedBall_subset_ball one_lt_two) hq.1)
    rw [← e.injOn hqs (hPs hp) he] at hp
    exact (ne_of_lt (mem_ball_zero_iff.1 hp.1)) (mem_sphere_zero_iff_norm.1 hq.1)
  set P₀ : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) := ball 0 1 ×ˢ {(0 : ℝ × ℝ)}ᶜ with hP₀
  have hP₀s : P₀ ⊆ e.source := fun p hp => hPs ⟨hp.1, mem_univ _⟩
  have hUV : U ∩ V = e '' P₀ := by
    ext a
    constructor
    · rintro ⟨ha, p, hp, rfl⟩
      refine ⟨p, ⟨hp.1, fun h => ha (Or.inr ⟨p, ?_, rfl⟩)⟩, rfl⟩
      rw [mem_singleton_iff] at h
      exact ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hp.1).le, congrArg Prod.fst h,
        congrArg Prod.snd h⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, ⟨hp.1, mem_univ _⟩, rfl⟩
      rintro (h | ⟨q, hq, he⟩)
      · exact hVF p ⟨hp.1, mem_univ _⟩ h
      · rw [← e.injOn (hDs hq) (hP₀s hp) he] at hp
        exact hp.2 (Prod.ext hq.2.1 hq.2.2)
  have hpc : IsPathConnected (U ∩ V) := by
    rw [hUV]
    have hP₀c : IsPathConnected P₀ :=
      ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPathConnected
          ⟨0, mem_ball_self one_pos⟩).prod
        (isPathConnected_compl_singleton_of_one_lt_rank (by
          rw [← Module.finrank_eq_rank]; simp) 0)
    exact hP₀c.image' (e.continuousOn.mono hP₀s)
  -- the common part retracts onto the meridian
  let φ := e.homeomorphOfImageSubsetSource hP₀s hUV.symm
  let c : P₀ → ℂ := fun p => ⟨p.1.2.1, p.1.2.2⟩
  have hcc : Continuous c :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_subtype_val.snd)
  have hc : ∀ p, ‖c p‖ ≠ 0 := fun p => by
    rw [norm_ne_zero_iff]
    intro h
    exact p.2.2 (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  have hk : ∀ (t : I) (p : P₀), 0 < (1 - (t : ℝ)) + (t : ℝ) / ‖c p‖ := fun t p => by
    have hpos : 0 < ‖c p‖ := (norm_nonneg _).lt_of_ne' (hc p)
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]; simp
    · have := div_pos h hpos
      have := t.2.2
      linarith
  have hmem : ∀ (t : I) (p : P₀), ((1 - (t : ℝ)) • p.1.1,
      ((1 - (t : ℝ)) + (t : ℝ) / ‖c p‖) • p.1.2) ∈ P₀ := fun t p => by
    refine ⟨?_, ?_⟩
    · have h := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1) p.2.1 (mem_ball_self one_pos)
        (sub_nonneg.2 t.2.2) t.2.1
        (by ring)
      simpa using h
    · rw [mem_compl_singleton_iff]
      exact smul_ne_zero (hk t p).ne' p.2.2
  let H : C(I × P₀, P₀) := ⟨fun z => ⟨_, hmem z.1 z.2⟩, by
    have hl : Continuous fun z : I × P₀ => (z.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    have hp₁ : Continuous fun z : I × P₀ => z.2.1 := continuous_subtype_val.comp continuous_snd
    exact Continuous.subtype_mk (((continuous_const.sub hl).smul hp₁.fst).prodMk
      (((continuous_const.sub hl).add (hl.div (hcc.norm.comp continuous_snd) fun z => hc z.2)).smul
        hp₁.snd)) _⟩
  let r : C(P₀, Circle) := ⟨fun p => ⟨c p / (‖c p‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (hc p)])⟩,
    Continuous.subtype_mk (hcc.div (by fun_prop) fun p => by exact_mod_cast hc p) _⟩
  let ψ : C(↥(U ∩ V), U) := ContinuousMap.inclusion inter_subset_left
  let φc : C(P₀, ↥(U ∩ V)) := ⟨φ, φ.continuous⟩
  let φi : C(↥(U ∩ V), P₀) := ⟨φ.symm, φ.symm.continuous⟩
  have hhom : (ψ.comp φc).Homotopic (m.comp r) := by
    refine ⟨{ toContinuousMap := (ψ.comp φc).comp H, map_zero_left := fun p => ?_,
              map_one_left := fun p => ?_ }⟩
    · simp [H]
    · refine Subtype.ext (show e (H (1, p)).1 = (m (r p) : M) from ?_)
      refine Eq.trans ?_ (hm (r p)).symm
      congr 1
      change ((1 - (1 : ℝ)) • p.1.1, ((1 - (1 : ℝ)) + 1 / ‖c p‖) • p.1.2) =
        ((0 : EuclideanSpace ℝ (Fin 2)), (c p / (‖c p‖ : ℂ)).re, (c p / (‖c p‖ : ℂ)).im)
      simp only [Complex.div_ofReal_re, Complex.div_ofReal_im]
      ext <;> simp [c, div_eq_inv_mul]
  have hnullW : ψ.Nullhomotopic := by
    obtain ⟨y, hy⟩ := (hnull.comp_left r)
    refine ⟨y, ?_⟩
    have h := (hhom.trans hy).comp (ContinuousMap.Homotopic.refl φi)
    convert h using 1
    · ext a
      simp [ψ, φc, φi]
    · rfl
  -- the union of the two open sets
  have hsub : U ⊆ Fᶜ := compl_subset_compl.2 subset_union_left
  have hVsub : V ⊆ Fᶜ := by rintro _ ⟨p, hp, rfl⟩; exact hVF p hp
  have hcover : Fᶜ ⊆ U ∪ V := fun a ha => by
    by_cases haD : a ∈ D
    · obtain ⟨p, hp, rfl⟩ := haD
      refine Or.inr ⟨p, ⟨?_, mem_univ _⟩, rfl⟩
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hp.1) fun h => ha ?_)
      have h' : e p ∈ e '' (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ univ ×ˢ ({0} : Set ℝ)) :=
        ⟨p, ⟨mem_sphere_zero_iff_norm.2 h, mem_univ _, hp.2.2⟩, rfl⟩
      rw [← hFe] at h'
      exact h'.2
    · exact Or.inl fun h => h.elim ha haD
  have heq : U ∪ V = Fᶜ := (union_subset hsub hVsub).antisymm hcover
  refine ⟨heq ▸ hUc.union hVs.isPathConnected hpc.nonempty, fun x => ?_⟩
  set U' : Set ↥Fᶜ := Subtype.val ⁻¹' U
  set V' : Set ↥Fᶜ := Subtype.val ⁻¹' V
  let eU : U ≃ₜ U' :=
    { toFun := fun a => ⟨⟨a.1, hsub a.2⟩, a.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun a => rfl
      right_inv := fun y => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eV : V ≃ₜ V' :=
    { toFun := fun a => ⟨⟨a.1, hVsub a.2⟩, a.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun a => rfl
      right_inv := fun y => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have : SimplyConnectedSpace V := hVs
  have hUc' : IsPathConnected U' := IsInducing.subtypeVal.isPathConnected_iff.2 (by
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hsub])
  have hW' : IsPathConnected (U' ∩ V') := by
    rw [← preimage_inter]
    exact IsInducing.subtypeVal.isPathConnected_iff.2 (by
      rwa [Subtype.image_preimage_coe, inter_eq_right.2 (inter_subset_left.trans hsub)])
  let g : C(↥(U' ∩ V'), ↥(U ∩ V)) :=
    ⟨fun y => ⟨y.1.1, y.2⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hnull' : (ContinuousMap.inclusion (inter_subset_left : U' ∩ V' ⊆ U')).Nullhomotopic :=
    ((hnullW.comp_left g).comp_right (eU : C(U, U')))
  have h1 := FundamentalGroup.bijective_map_val_of_nullhomotopic
      (hUo.preimage continuous_subtype_val)
    (hVo.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y : ↥Fᶜ => hcover y.2) hUc'
    eV.symm.toHomotopyEquiv.simplyConnectedSpace hW' hnull' (eU x)
  have h2 : Function.Bijective (FundamentalGroup.map (eU : C(U, U')) x) :=
    FundamentalGroup.map_homeomorph_bijective eU x
  have hcomp : (FundamentalGroup.map (ContinuousMap.inclusion hsub) x : _ → _) =
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U', ↥Fᶜ)) (eU x)) ∘
        (FundamentalGroup.map (eU : C(U, U')) x) := by
    funext q
    induction q using Quotient.inductionOn with
    | h p => rfl
  rw [hcomp]
  exact h1.comp h2

end Knot.AlexanderOne
