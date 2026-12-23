/-
Two positive structures on the complement of the Whitehead link have Möbius-conjugate groups.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.EquivariantDegree
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveLift
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveOriented
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Cusps
import Canon.Lemmas.FurtherTheory.ChernSimons.Conjugation
import Canon.Lemmas.Hyperbolic.Whitehead.Rigidity

/-!
# Positive structures on a manifold of the Whitehead link

Every isomorphism from the group of the Whitehead link to the group of a complete structure is the
conjugation by an isometry, as the two generators go to parabolics and the longitude word leaves
two complex conjugate choices. When the isomorphism comes from the lift of the identity between
two positive structures this isometry has degree one, so it is a Möbius transformation.

## Main results

* `FurtherTheory.ChernSimons.exists_conj_of_mulEquiv`
* `FurtherTheory.ChernSimons.exists_mulEquiv_lift_id`
* `FurtherTheory.ChernSimons.exists_moebius_conj_of_isPositive`
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure Set Filter TopManifold
  FiniteTypeFoundations.LocalDegree Hyperbolic.Whitehead
open scoped MatrixGroups Manifold Topology ComplexConjugate

namespace FurtherTheory.ChernSimons

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Every isomorphism out of the group of the Whitehead link is a conjugation** by an isometry
of hyperbolic space. -/
theorem exists_conj_of_mulEquiv (S₀ : CompleteStructure X) (S : CompleteStructure Y)
    (h₀ : S₀.Γ = Hyperbolic.Whitehead.group) (φ : S₀.Γ ≃* S.Γ) :
    ∃ K : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ γ : S₀.Γ, (φ γ).1 = K * γ.1 * K⁻¹ := by
  obtain ⟨a, ha⟩ : ∃ a : S₀.Γ, a.1 = translation 1 :=
    ⟨⟨_, h₀ ▸ Subgroup.subset_closure (mem_insert _ _)⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S₀.Γ, b.1 = moebius (parabolicMatrix 0 (-1 + Complex.I)) :=
    ⟨⟨_, h₀ ▸ Subgroup.subset_closure (mem_insert_of_mem _ rfl)⟩, rfl⟩
  set la := a * b * a * b⁻¹ * a⁻¹ * b⁻¹ * a * b with hla
  set lb := a * b * a⁻¹ * b⁻¹ * a⁻¹ * b * a with hlb
  have hla' : la.1 = translation (-2 * Complex.I) := by
    simp only [hla, Subgroup.coe_mul, InvMemClass.coe_inv, ha, hb]
    exact longitude_translation
  have hlb' : lb.1 = moebius (parabolicMatrix 0 (3 + Complex.I)) := by
    simp only [hlb, Subgroup.coe_mul, InvMemClass.coe_inv, ha, hb]
    exact longitude_parabolicMatrix
  let f : S₀.Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) := S.Γ.subtype.comp φ.toMonoidHom
  have hinj : Function.Injective f := Subtype.val_injective.comp φ.injective
  have hab : f a * f b ≠ f b * f a := by
    rw [← map_mul, ← map_mul, Ne, hinj.eq_iff]
    intro h
    have h1 := congrArg Subtype.val h
    simp only [Subgroup.coe_mul, ha, hb] at h1
    have h2 : (-1 + Complex.I : ℂ) = 0 := (lower_left_eq_zero_of_commute_translation h1.symm).1
    have h3 := congrArg Complex.re h2
    simp at h3
  have hala : a * la = la * a := Subtype.ext <| by
    simp only [Subgroup.coe_mul, ha, hla', ← translation_add, add_comm]
  have hblb : b * lb = lb * b := Subtype.ext <| by
    simp only [Subgroup.coe_mul, hb, hlb', ← map_mul, parabolicMatrix_mul, add_comm]
  have hinda : ∀ m n : ℤ, f a ^ m * f la ^ n = 1 → m = 0 ∧ n = 0 := fun m n h => by
    rw [← map_zpow, ← map_zpow, ← map_mul, ← map_one f, hinj.eq_iff] at h
    have h1 := congrArg Subtype.val h
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_one, ha, hla', translation_zpow,
      ← translation_add, ← translation_zero] at h1
    have h2 := translation_injective h1
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp at hre him
    exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩
  have hindb : ∀ m n : ℤ, f b ^ m * f lb ^ n = 1 → m = 0 ∧ n = 0 := fun m n h => by
    rw [← map_zpow, ← map_zpow, ← map_mul, ← map_one f, hinj.eq_iff] at h
    have h1 := congrArg Subtype.val h
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_one, hb, hlb', ← map_zpow,
      parabolicMatrix_zpow, ← map_mul, parabolicMatrix_mul] at h1
    have h2 := (moebius_parabolicMatrix_eq_one_iff _ _).1 h1
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp at hre him
    have hre' : -m + 3 * n = 0 := by exact_mod_cast (by linarith : -(m : ℝ) + 3 * n = 0)
    have him' : m + n = 0 := by exact_mod_cast him
    omega
  obtain ⟨h₁, ha₁⟩ := exists_eq_conj_translation_of_commute S.free S.properlyDiscontinuous
    (φ a).2 (φ la).2 (show f a * f la = f la * f a by rw [← map_mul, ← map_mul, hala]) hinda
  obtain ⟨h₂, hb₁⟩ := exists_eq_conj_translation_of_commute S.free S.properlyDiscontinuous
    (φ b).2 (φ lb).2 (show f b * f lb = f lb * f b by rw [← map_mul, ← map_mul, hblb]) hindb
  obtain ⟨k, y, hy, hka, hkb⟩ := exists_conj_eq_translation_and_eq_moebius_parabolicMatrix
    one_ne_zero one_ne_zero (a := f a) (b := f b) ha₁ hb₁ hab
  -- the image of the first longitude commutes with the translation by `1`
  let ψ := (MulAut.conj k).toMonoidHom.comp f
  have hψa : ψ a = translation 1 := hka
  have hψb : ψ b = moebius (parabolicMatrix 0 y) := hkb
  have hcomm : ψ la * translation 1 = translation 1 * ψ la := by
    rw [← hψa, ← map_mul, ← map_mul, hala]
  rw [show ψ la = moebius (translationMatrix 1 * parabolicMatrix 0 y * translationMatrix 1 *
      (parabolicMatrix 0 y)⁻¹ * (translationMatrix 1)⁻¹ * (parabolicMatrix 0 y)⁻¹ *
      translationMatrix 1 * parabolicMatrix 0 y) by
    simp only [hla, map_mul, map_inv, hψa, hψb, moebius_translationMatrix]] at hcomm
  have h10 := (lower_left_eq_zero_of_commute_translation hcomm).1
  rw [longitudeWord_apply_one_zero] at h10
  have hy2 : (y + 1) ^ 2 = Complex.I ^ 2 := by
    have h1 : y ^ 2 + 2 * y + 2 = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h10) with h | h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) hy
      · exact h
    rw [Complex.I_sq]
    linear_combination h1
  have htop : Subgroup.closure ({a, b} : Set S₀.Γ) = ⊤ := by
    apply Subgroup.map_injective S₀.Γ.subtype_injective
    rw [MonoidHom.map_closure, image_pair, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
      Subgroup.subtype_apply, Subgroup.subtype_apply, ha, hb]
    exact h₀.symm
  have key : ∀ G : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      G * f a * G⁻¹ = a.1 → G * f b * G⁻¹ = b.1 → ∀ γ : S₀.Γ, f γ = G⁻¹ * γ.1 * G := by
    intro G hGa hGb γ
    have e : (MulAut.conj G).toMonoidHom.comp f = S₀.Γ.subtype := by
      refine MonoidHom.eq_of_eqOn_dense htop ?_
      rintro x (rfl | rfl)
      exacts [hGa, hGb]
    rw [show γ.1 = G * f γ * G⁻¹ from (DFunLike.congr_fun e γ).symm]
    group
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy2 with h | h
  · refine ⟨k⁻¹, fun γ => ?_⟩
    rw [inv_inv]
    refine key k (hka.trans ha.symm) (hkb.trans ?_) γ
    rw [hb, show y = -1 + Complex.I by linear_combination h]
  · refine ⟨(reflection * k)⁻¹, fun γ => ?_⟩
    rw [inv_inv]
    have hconj : ∀ u, reflection * k * u * (reflection * k)⁻¹ =
        reflection * (k * u * k⁻¹) * reflection := fun u => by
      rw [mul_inv_rev, reflection_inv]
      simp only [mul_assoc]
    refine key _ ?_ ?_ γ
    · rw [hconj, hka, reflection_mul_translation_mul_reflection, map_one, ha]
    · rw [hconj, hkb, reflection_mul_moebius_mul_reflection, map_conj_parabolicMatrix, map_zero,
        show y = -1 - Complex.I by linear_combination h, hb]
      congr 2
      simp

/-- The identity of the space lifts to a homeomorphism of hyperbolic space that carries the group
of one structure to that of the other. -/
theorem exists_mulEquiv_lift_id (S S' : CompleteStructure X) :
    ∃ (θ : S.Γ ≃* S'.Γ) (F : UpperHalfSpace ≃ₜ UpperHalfSpace),
      (∀ p, S'.proj (F p) = S.proj p) ∧ ∀ (γ : S.Γ) p, F (γ.1 p) = (θ γ).1 (F p) := by
  have : LocallyPathConnectedSpace UpperHalfSpace :=
    isOpenEmbedding_coordinates.locallyPathConnectedSpace
  have : SimplyConnectedSpace UpperHalfSpace := inferInstance
  set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨q₀, hq₀⟩ := S'.proj_surj (S.proj p₀)
  obtain ⟨f, ⟨hf₀, hf'⟩, -⟩ := S'.proj_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨S.proj, S.proj_continuous⟩ p₀ q₀ hq₀
  obtain ⟨G, ⟨hG₀, hG'⟩, -⟩ := S.proj_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨S'.proj, S'.proj_continuous⟩ q₀ p₀ hq₀.symm
  have hf : ∀ p, S'.proj (f p) = S.proj p := congrFun hf'
  have hG : ∀ p, S.proj (G p) = S'.proj p := congrFun hG'
  have hGf : ∀ p, G (f p) = p := congrFun (S.proj_isCoveringMap.eq_of_comp_eq
    (g₁ := fun p => G (f p)) (g₂ := id) (G.continuous.comp f.continuous) continuous_id
    (funext fun p => (hG _).trans (hf p)) p₀ (by simp [hf₀, hG₀]))
  have hfG : ∀ p, f (G p) = p := congrFun (S'.proj_isCoveringMap.eq_of_comp_eq
    (g₁ := fun p => f (G p)) (g₂ := id) (f.continuous.comp G.continuous) continuous_id
    (funext fun p => (hf _).trans (hG p)) q₀ (by simp [hf₀, hG₀]))
  have horb : ∀ {T : CompleteStructure X} (δ : T.Γ) p, T.proj (δ.1 p) = T.proj p :=
    fun {T} δ p => T.proj_eq_iff_exists_apply_eq.2 ⟨δ.1, δ.2, rfl⟩
  have hconj : ∀ γ : S.Γ, ∃ δ : S'.Γ, ∀ p, f (γ.1 p) = δ.1 (f p) := fun γ => by
    have hγ : ∀ p, S'.proj (f (γ.1 p)) = S'.proj (f p) := fun p => by
      rw [hf, hf, horb]
    obtain ⟨δ, hδ, e⟩ := S'.proj_eq_iff_exists_apply_eq.1 (hγ p₀)
    exact ⟨⟨δ, hδ⟩, congrFun (S'.proj_isCoveringMap.eq_of_comp_eq
      (g₁ := fun p => f (γ.1 p)) (g₂ := fun p => δ (f p)) (f.continuous.comp γ.1.continuous)
      (δ.continuous.comp f.continuous)
      (funext fun p => (hγ p).trans (horb ⟨δ, hδ⟩ _).symm) p₀ e.symm)⟩
  choose e he using hconj
  have huniq : ∀ {T : CompleteStructure X} {a b : T.Γ} {p : UpperHalfSpace},
      a.1 p = b.1 p → a = b := fun {T a b p} hab => by
    refine (inv_mul_eq_one.1 (Subtype.ext (T.free _ (b⁻¹ * a).2 p ?_))).symm
    show b.1.symm (a.1 p) = p
    rw [hab, IsometryEquiv.symm_apply_apply]
  let θ : S.Γ →* S'.Γ := MonoidHom.mk' e fun γ γ' => huniq (p := f p₀) <| by
    show (e (γ * γ')).1 (f p₀) = (e γ).1 ((e γ').1 (f p₀))
    rw [← he, ← he, ← he]
    rfl
  refine ⟨MulEquiv.ofBijective θ ⟨fun γ γ' hγ => huniq (p := p₀) ?_, fun δ => ?_⟩,
    ⟨⟨f, G, hGf, hfG⟩, f.continuous, G.continuous⟩, hf, he⟩
  · rw [← hGf (γ.1 p₀), ← hGf (γ'.1 p₀), he, he]
    exact congrArg (fun δ : S'.Γ => G (δ.1 (f p₀))) hγ
  · obtain ⟨γ, hγ, hγe⟩ : ∃ γ ∈ S.Γ, γ p₀ = G (δ.1 (f p₀)) :=
      S.proj_eq_iff_exists_apply_eq.1 (by rw [hG, horb, hf])
    exact ⟨⟨γ, hγ⟩, huniq (p := f p₀) <| by
      show (e ⟨γ, hγ⟩).1 (f p₀) = _
      rw [← he, show (⟨γ, hγ⟩ : S.Γ).1 p₀ = G (δ.1 (f p₀)) from hγe, hfG]⟩

/-- The reflection of hyperbolic space has degree `-1`. -/
theorem carries_reflection (p : UpperHalfSpace) :
    Carries stdClass ((-1 : ℤ) • stdClass) (coordMap reflection) p.coordinates := by
  let τ : E3 ≃ₜ E3 :=
    { toFun := fun v : E3 => !₂[v 1, v 0, v 2]
      invFun := fun v : E3 => !₂[v 1, v 0, v 2]
      left_inv := fun v => by ext k; fin_cases k <;> simp
      right_inv := fun v => by ext k; fin_cases k <;> simp
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        fin_cases k <;> simp <;> fun_prop)
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        fin_cases k <;> simp <;> fun_prop) }
  refine (carries_of_semiconj_reflect (s := fun v : E3 => !₂[v 0, -(v 1), v 2]) τ (fun w => ?_)
    p.coordinates).congr ?_
  · ext k
    fin_cases k <;>
      simp [τ, DoubleModels.reflect_apply_zero, DoubleModels.reflect_apply_of_ne]
  · filter_upwards [isOpenEmbedding_coordinates.isOpen_range.mem_nhds ⟨p, rfl⟩]
    rintro _ ⟨q, rfl⟩
    rw [coordMap_apply]
    ext k
    fin_cases k <;>
      simp [UpperHalfSpace.coordinates, reflection]

/-- An isometry that conjugates the group as a homeomorphism of degree one does is a Möbius
transformation. -/
theorem exists_moebius_eq {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (F : UpperHalfSpace ≃ₜ UpperHalfSpace)
    (φ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hF : ∀ γ ∈ S.Γ, ∀ x, F (γ x) = φ (γ (φ.symm (F x))))
    (hpres : PreservesStandardOrientation (coordMap F) (range UpperHalfSpace.coordinates)) :
    ∃ A : SL(2, ℂ), φ = moebius A := by
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection φ
  · exact ⟨A, hA⟩
  exfalso
  obtain ⟨D⟩ := exists_admissibleData hΓ h
  set G := F.trans φ.toHomeomorph.symm
  have hG : ∀ γ ∈ S.Γ, ∀ x, G (γ x) = γ (G x) := fun γ hγ x => by
    show φ.symm (F (γ x)) = γ (φ.symm (F x))
    rw [hF γ hγ, IsometryEquiv.symm_apply_apply]
  let p : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  have h1 := h.carries_of_equivariant hΓ D G hG p
  obtain ⟨hc, hi⟩ := continuousOn_injOn_coordMap F.continuous F.injective
  have h2 := (preservesStandardOrientation_iff isOpenEmbedding_coordinates.isOpen_range hc hi).1
    hpres _ ⟨p, rfl⟩
  have hrm : Carries stdClass ((-1 : ℤ) • stdClass) (coordMap φ) (G p).coordinates := by
    have hm := carries_comp_degree (b := 1) (carries_reflection (G p))
      (g := coordMap (moebius A))
      (by rw [one_smul, coordMap_apply]; exact carries_moebius A _)
    rw [mul_one] at hm
    refine hm.congr ((coordMap_comp_eventuallyEq _ _ _).trans (Eventually.of_forall fun v => ?_))
    rw [hA]
    rfl
  have h3 := carries_comp_degree (a := 1) (f := coordMap G) (g := coordMap φ)
    (x := p.coordinates) (b := -1) (by rwa [one_smul]) (by rwa [coordMap_apply])
  rw [one_mul] at h3
  have h4 : Carries stdClass ((-1 : ℤ) • stdClass) (coordMap F) p.coordinates := by
    refine h3.congr ((coordMap_comp_eventuallyEq _ _ _).trans (Eventually.of_forall fun v => ?_))
    rw [show (φ : UpperHalfSpace → UpperHalfSpace) ∘ G = F from
      funext fun x => φ.apply_symm_apply (F x)]
  exact absurd (degree_unique (.inl rfl) (.inr rfl) (by rwa [one_smul]) h4) (by norm_num)

/-- A structure with the group of the Whitehead link has coordinates of its cusps. -/
theorem exists_isCuspCoordinates_of_group {S : CompleteStructure X}
    (h₀ : S.Γ = Hyperbolic.Whitehead.group) :
    ∃ (m l : Fin 2 → S.Γ) (g : Fin 2 → SL(2, ℂ)) (a b : Fin 2 → ℂ),
      S.IsCuspCoordinates m l g a b := by
  obtain ⟨m, l, h⟩ := exists_isCuspCoordinates_of_map (T := S) (A := 1)
    FiniteTypeFoundations.Whitehead.isCuspCoordinates
    (by rw [h₀, map_one, map_one]; exact (Subgroup.map_id _).symm)
  exact ⟨m, l, _, _, _, h⟩

/-- **Two positive structures of which one has the group of the Whitehead link have groups that
are conjugate by a Möbius transformation.** -/
theorem exists_moebius_conj_of_isPositive {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S S' : CompleteStructure M} (hS : S.IsPositive o)
    (h₀ : S.Γ = Hyperbolic.Whitehead.group) (hS' : S'.IsPositive o) :
    ∃ A : SL(2, ℂ), S'.Γ = S.Γ.map (MulAut.conj (moebius A)).toMonoidHom := by
  obtain ⟨θ, F, hproj, hF⟩ := exists_mulEquiv_lift_id S S'
  obtain ⟨K, hK⟩ := exists_conj_of_mulEquiv S S' h₀ θ
  obtain ⟨m, l, g, a, b, h⟩ := exists_isCuspCoordinates_of_group h₀
  obtain ⟨A, rfl⟩ := exists_moebius_eq hS.isOriented h F K (fun γ hγ x => by
    rw [hF ⟨γ, hγ⟩ x, hK ⟨γ, hγ⟩]
    rfl) (preservesStandardOrientation_of_isPositive hS hS' F hproj)
  refine ⟨A, ?_⟩
  ext δ
  rw [Subgroup.mem_map]
  refine ⟨fun hδ => ?_, ?_⟩
  · obtain ⟨γ, hγ⟩ := θ.surjective ⟨δ, hδ⟩
    exact ⟨γ.1, γ.2, (hK γ).symm.trans (congrArg Subtype.val hγ)⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact (congrArg (· ∈ S'.Γ) (hK ⟨γ, hγ⟩)).mp (θ ⟨γ, hγ⟩).2

end FurtherTheory.ChernSimons

end
