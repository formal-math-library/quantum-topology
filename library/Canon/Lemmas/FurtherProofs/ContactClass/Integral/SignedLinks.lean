/-
Links between systems of orientations of two pairs of tori.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Pullback
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedSigns

/-!
# Signed links

Two manifolds with pairs of tori are identified by a homeomorphism.  They are linked when a
diffeomorphism that is isotopic to it relative to the tori carries the systems of orientations of
the one to those of the other, after transport along tamed paths of almost complex structures, and
keeps the signed counts of discs between given points.  The tamed paths pass through given sets, one
for each time.  Links can be inverted and composed.

## Main definitions

* `FurtherProofs.ContactClass.IsIsotopicRel T g`: the map `g` is isotopic to the identity relative
  to `T`.
* `FurtherProofs.ContactClass.IsFormTamed Tα Tβ J`: a path is tamed by alternating forms.
* `FurtherProofs.ContactClass.PassesThrough 𝒬 t t' L`: paths that pass through given sets.
* `FurtherProofs.ContactClass.SignedLink`: links.

## Main results

* `FurtherProofs.ContactClass.SignedLink.symm`, `FurtherProofs.ContactClass.SignedLink.trans`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.Conjugation HeegaardFloer.ModuliTransport
  HeegaardFloer.PathCoefficients FloerAnalysis
open FarFloer.Sutured (pushRep classImage intersectionImage)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.ContactClass

section Isotopy

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {T : Set X} {T' : Set X'}
  {g g' : X → X}

/-- The map `g` is joined to the identity by bijections that fix the points of `T`. -/
def IsIsotopicRel (T : Set X) (g : X → X) : Prop :=
  ∃ G : ℝ → X → X, ContinuousOn (fun p : ℝ × X => G p.1 p.2) (Icc 0 1 ×ˢ univ) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, Bijective (G τ) ∧ ∀ x ∈ T, G τ x = x) ∧ (∀ x, G 0 x = x) ∧
    ∀ x, G 1 x = g x

/-- The end of the isotopy fixes the points of the set. -/
theorem IsIsotopicRel.apply_eq (h : IsIsotopicRel T g) {x : X} (hx : x ∈ T) : g x = x := by
  obtain ⟨G, -, hT, -, h1⟩ := h
  exact (h1 x).symm.trans ((hT 1 (right_mem_Icc.2 zero_le_one)).2 x hx)

/-- The identity is isotopic to itself. -/
theorem isIsotopicRel_id : IsIsotopicRel T id :=
  ⟨fun _ => id, continuousOn_snd, fun _ _ => ⟨bijective_id, fun _ _ => rfl⟩, fun _ => rfl,
    fun _ => rfl⟩

/-- Isotopies compose. -/
theorem IsIsotopicRel.comp (h' : IsIsotopicRel T g') (h : IsIsotopicRel T g) :
    IsIsotopicRel T (g' ∘ g) := by
  obtain ⟨G, hG, hT, h0, h1⟩ := h
  obtain ⟨G', hG', hT', h0', h1'⟩ := h'
  refine ⟨fun τ => G' τ ∘ G τ, ?_, fun τ hτ => ⟨(hT' τ hτ).1.comp (hT τ hτ).1, fun x hx => ?_⟩,
    fun x => by simp [h0, h0'], fun x => by simp [h1, h1']⟩
  · exact hG'.comp (continuousOn_fst.prodMk hG) fun p hp => ⟨hp.1, mem_univ _⟩
  · exact (congrArg (G' τ) ((hT τ hτ).2 x hx)).trans ((hT' τ hτ).2 x hx)

/-- Isotopies are carried by homeomorphisms. -/
theorem IsIsotopicRel.conj {k : X' → X'} (h : IsIsotopicRel T' k) (H : X ≃ₜ X')
    (hT : MapsTo H T T') : IsIsotopicRel T (H.symm ∘ k ∘ H) := by
  obtain ⟨G, hG, hGT, h0, h1⟩ := h
  refine ⟨fun τ => H.symm ∘ G τ ∘ H, ?_, fun τ hτ =>
    ⟨H.symm.bijective.comp ((hGT τ hτ).1.comp H.bijective), fun x hx => ?_⟩, fun x => by simp [h0],
    fun x => by simp [h1]⟩
  · exact H.symm.continuous.comp_continuousOn (hG.comp
      (continuous_fst.prodMk (H.continuous.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, mem_univ _⟩)
  · exact (congrArg H.symm ((hGT τ hτ).2 _ (hT hx))).trans (H.symm_apply_apply x)

/-- The inverse is isotopic to the identity. -/
theorem IsIsotopicRel.symm [CompactSpace X] [T2Space X] {e : X ≃ X} (h : IsIsotopicRel T e) :
    IsIsotopicRel T e.symm := by
  obtain ⟨G, hG, hT, h0, h1⟩ := h
  let E : ∀ τ : Icc (0 : ℝ) 1, X ≃ X := fun τ => Equiv.ofBijective (G τ) (hT τ τ.2).1
  let F : Icc (0 : ℝ) 1 × X ≃ Icc (0 : ℝ) 1 × X :=
    ⟨fun p => (p.1, E p.1 p.2), fun p => (p.1, (E p.1).symm p.2), fun p => by simp,
      fun p => by simp⟩
  have hF : Continuous F := continuous_fst.prodMk
    (hG.comp_continuous (f := fun p : Icc (0 : ℝ) 1 × X => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p => ⟨p.1.2, mem_univ _⟩)
  have hF' : Continuous F.symm := (hF.homeoOfEquivCompactToT2 (f := F)).symm.continuous
  classical
  refine ⟨fun τ => if hτ : τ ∈ Icc (0 : ℝ) 1 then (E ⟨τ, hτ⟩).symm else id, ?_, fun τ hτ => ?_,
    fun x => ?_, fun x => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_snd.comp hF').comp (f := fun p : ↥(Icc (0 : ℝ) 1 ×ˢ (univ : Set X)) =>
      ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) 1), p.1.2)) (by fun_prop)).congr fun p => ?_
    simp only [domRestrict_apply, dif_pos p.2.1]
    rfl
  · dsimp only
    rw [dif_pos hτ]
    exact ⟨Equiv.bijective _, fun x hx => (Equiv.symm_apply_eq _).2 ((hT τ hτ).2 x hx).symm⟩
  · dsimp only
    rw [dif_pos (left_mem_Icc.2 zero_le_one)]
    exact (Equiv.symm_apply_eq _).2 (h0 x).symm
  · dsimp only
    rw [dif_pos (right_mem_Icc.2 zero_le_one)]
    exact (Equiv.symm_apply_eq _).2 ((h1 _).trans (e.apply_symm_apply x)).symm

end Isotopy

variable {d : ℕ} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [TopologicalSpace X''] [ChartedSpace (Fin d → ℂ) X'']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X''] {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {Tα'' Tβ'' : Set X''}

/-- At every point one alternating form tames all the members of the path of almost complex
structures, and the tangent vectors of both subsets are isotropic for it. -/
def IsFormTamed (Tα Tβ : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
    ∀ x : X, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      (∀ v, β v v = 0) ∧ (∀ r ∈ Icc (0 : ℝ) 1, ∀ v ≠ 0, 0 < β v (J r x v)) ∧
      ∀ T ∈ ({Tα, Tβ} : Set (Set X)),
        x ∈ T → ∀ v ∈ tangentVectors T x, ∀ w ∈ tangentVectors T x, β v w = 0

/-- Tamed paths are tamed by alternating forms. -/
theorem isFormTamed_of_isTamedPath {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJ : IsTamedPath Tα Tβ J) : IsFormTamed Tα Tβ J := by
  refine ⟨hJ.1, fun x => ?_⟩
  obtain ⟨β, hβ, hpos, hα, hβ'⟩ := hJ.2 x
  refine ⟨β, fun v => by linarith [hβ.skew v v], hpos, ?_⟩
  rintro T (rfl | rfl)
  exacts [hα, hβ']

/-- Diffeomorphisms carry these paths to such paths. -/
theorem IsFormTamed.carried {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsFormTamed Tα Tβ J) (hα : Φ '' Tα = Tα')
    (hβ : Φ '' Tβ = Tβ') : IsFormTamed Tα' Tβ' (carriedPath Φ J) := by
  have hi := intertwines_carriedPath Φ J
  refine ⟨isAlmostComplexPath_of_intertwines hi hJ.1, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Φ.surjective y
  obtain ⟨β, h0, hpos, hT⟩ := hJ.2 x
  set B := diffeoDeriv Φ.symm (Φ x)
  have hback : ∀ {T : Set X} {T' : Set X'}, Φ '' T = T' → Φ x ∈ T' → ∀ v ∈ tangentVectors T' (Φ x),
      x ∈ T ∧ B v ∈ tangentVectors T x := by
    rintro T _ rfl hx v hv
    have h1 := diffeoDeriv_mem_tangentVectors (Φ := Φ.symm) (T := Φ '' T) (T' := T)
      (by rintro _ ⟨y, hy, rfl⟩; rwa [Φ.symm_apply_apply]) hv
    rw [Φ.symm_apply_apply] at h1
    exact ⟨Φ.injective.mem_set_image.1 hx, h1⟩
  refine ⟨β.bilinearComp B B, fun v => h0 _, fun r hr v hv => ?_, fun T hT' hx v hv w hw => ?_⟩
  · obtain ⟨u, rfl⟩ := mfderiv_surjective Φ x v
    have h1 : ∀ w, B (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x w) = w :=
      diffeoDeriv_symm_diffeoDeriv Φ x
    exact lt_of_lt_of_eq (hpos r hr u fun h =>
      hv ((congrArg _ h).trans (map_zero (diffeoDeriv Φ x)))) (congrArg₂ (fun a b => β a b)
      (h1 u) ((congrArg B (hi r x u)).symm.trans (h1 _))).symm
  · rcases hT' with rfl | rfl
    · exact hT Tα (Or.inl rfl) (hback hα hx v hv).1 _ (hback hα hx v hv).2 _ (hback hα hx w hw).2
    · exact hT Tβ (Or.inr rfl) (hback hβ hx v hv).1 _ (hback hβ hx v hv).2 _ (hback hβ hx w hw).2

/-- Carrying paths by a diffeomorphism is continuous along paths of almost complex structures. -/
theorem continuousOn_carriedPath {P : Type*} [TopologicalSpace P] {K : Set P}
    {L : P → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X') (hL : ContinuousOn L K)
    (hac : ∀ a ∈ K, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (L a)) :
    ContinuousOn (fun a => carriedPath Φ (L a)) K := fun a ha =>
  tendsto_of_intertwines (eventually_mem_nhdsWithin.mono hac) (hac a ha)
    (Eventually.of_forall fun _ => (intertwines_carriedPath Φ _).symm)
    (intertwines_carriedPath Φ _).symm (hL a ha)

section Joined

variable {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {L' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The second half of a joined path. -/
theorem joinedPath_of_le (hi : Intertwines Φ (L 1) (L' 0)) {τ : ℝ} (h : 1 / 2 ≤ τ) :
    joinedPath Φ L L' τ = carriedPath Φ.symm (L' (2 * τ - 1)) := by
  rcases h.eq_or_lt with rfl | h
  · rw [joinedPath, if_pos le_rfl, mul_one_div_cancel two_ne_zero, sub_self, carriedPath_eq hi.symm]
  · exact if_neg (not_le.2 h)

/-- Joined paths are continuous. -/
theorem continuousOn_joinedPath (hi : Intertwines Φ (L 1) (L' 0)) (hL : ContinuousOn L (Icc 0 1))
    (hL' : ContinuousOn L' (Icc 0 1))
    (hac : ∀ τ ∈ Icc (0 : ℝ) 1, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (L' τ)) :
    ContinuousOn (joinedPath Φ L L') (Icc 0 1) := by
  have hdom : MapsTo (fun τ : ℝ => 2 * τ - 1) (Icc (1 / 2) 1) (Icc 0 1) := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact (hL.comp (f := fun τ => 2 * τ) (by fun_prop) fun τ hτ =>
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).congr fun τ hτ => if_pos hτ.2
  · exact (continuousOn_carriedPath Φ.symm (hL'.comp (by fun_prop) hdom) fun τ hτ =>
      hac _ (hdom hτ)).congr fun τ hτ => joinedPath_of_le hi hτ.1

/-- Joined paths of tamed paths are tamed. -/
theorem isFormTamed_joinedPath (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ')
    (hi : Intertwines Φ (L 1) (L' 0)) (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed Tα Tβ (L τ))
    (hL' : ∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed Tα' Tβ' (L' τ)) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsFormTamed Tα Tβ (joinedPath Φ L L' τ) := by
  rcases le_total τ (1 / 2) with h | h
  · rw [joinedPath, if_pos h]
    exact hL _ ⟨by linarith [hτ.1], by linarith⟩
  · rw [joinedPath_of_le hi h]
    exact (hL' _ ⟨by linarith, by linarith [hτ.2]⟩).carried (FarFloer.Sutured.image_symm_eq hα)
      (FarFloer.Sutured.image_symm_eq hβ)

end Joined

section Times

variable {𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒬' : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')} {t t' t'' : ℝ}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {L' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}

/-- The paths `L τ` *pass through* the sets `𝒬 r` from the time `t` to the time `t'`, at a time that
moves smoothly and rests at both ends. -/
def PassesThrough (𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (t t' : ℝ)
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ τ ≤ 0, θ τ = t) ∧ (∀ τ, 1 ≤ τ → θ τ = t') ∧
    ∀ τ, L τ ∈ 𝒬 (θ τ)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Carried backwards the paths pass through the carried sets. -/
theorem PassesThrough.symm (h : PassesThrough 𝒬 t t' L)
    (hP : ∀ r, ∀ K ∈ 𝒬 r, carriedPath Φ K ∈ 𝒬' r) :
    PassesThrough 𝒬' t' t fun τ => carriedPath Φ (L (1 - τ)) := by
  obtain ⟨θ, hθ, h0, h1, hL⟩ := h
  exact ⟨fun τ => θ (1 - τ), hθ.comp (contDiff_const.sub contDiff_id),
    fun τ hτ => h1 _ (by linarith), fun τ hτ => h0 _ (by linarith), fun τ => hP _ _ (hL _)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- Joined paths pass through the sets of the first ones. -/
theorem PassesThrough.trans (h : PassesThrough 𝒬 t t' L) (h' : PassesThrough 𝒬' t' t'' L')
    (hP : ∀ r, ∀ K ∈ 𝒬' r, carriedPath Φ.symm K ∈ 𝒬 r) :
    PassesThrough 𝒬 t t'' (joinedPath Φ L L') := by
  obtain ⟨θ, hθ, h0, h1, hL⟩ := h
  obtain ⟨θ', hθ', h0', h1', hL'⟩ := h'
  refine ⟨fun τ => θ (2 * τ) + θ' (2 * τ - 1) - t', ((hθ.comp (contDiff_const.mul contDiff_id)).add
    (hθ'.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub contDiff_const,
    fun τ hτ => ?_, fun τ hτ => ?_, fun τ => ?_⟩
  · simp only [h0 (2 * τ) (by linarith), h0' (2 * τ - 1) (by linarith), add_sub_cancel_right]
  · simp only [h1 (2 * τ) (by linarith), h1' (2 * τ - 1) (by linarith), add_sub_cancel_left]
  · rcases le_or_gt τ (1 / 2) with h | h
    · simp only [joinedPath, if_pos h, h0' (2 * τ - 1) (by linarith), add_sub_cancel_right]
      exact hL _
    · simp only [joinedPath, if_neg h.not_ge, h1 (2 * τ) (by linarith), add_sub_cancel_left]
      exact hP _ _ (hL' _)

end Times

section Links

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'')}
  {C : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
  {C' : ∀ x y : ↥(Tα' ∩ Tβ'), WhitneyClass Tα' Tβ' (x : X') y → Prop}
  {C'' : ∀ x y : ↥(Tα'' ∩ Tβ''), WhitneyClass Tα'' Tβ'' (x : X'') y → Prop}
  {G : Set ↥(Tα ∩ Tβ)} {G' : Set ↥(Tα' ∩ Tβ')} {G'' : Set ↥(Tα'' ∩ Tβ'')}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {J'' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X''} {T : Set X} {T' : Set X'} {H : X ≃ₜ X'}
  {H' : X' ≃ₜ X''} {𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒬' : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')} {t t' t'' : ℝ}

/-- The systems of orientations `o` and `o'` *correspond* under the diffeomorphism `Φ` and the paths
`L τ`: the signs are carried, and the signed counts of the classes in `C` and `C'` between the
points of `G` agree. -/
def Correspond (C : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop)
    (C' : ∀ x y : ↥(Tα' ∩ Tβ'), WhitneyClass Tα' Tβ' (x : X') y → Prop) (G : Set ↥(Tα ∩ Tβ))
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')
    (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (o : CoherentOrientation 𝒥 Tα Tβ)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') : Prop :=
  CarriesSigns Φ L J' o o' ∧ ∀ x ∈ G, ∀ y ∈ G, ∀ x' y' : ↥(Tα' ∩ Tβ'), Φ x = x' → Φ y = y' →
    o'.signedCount J' x' y' (C' x' y') = o.signedCount (L 0) x y (C x y)

/-- The points of `G` and the path `J` are *linked* with `G'` and `J'` along the homeomorphism `H`:
some diffeomorphism that is isotopic to `H` relative to `T` carries `J`, deformed along tamed paths
that pass through the sets `𝒬 r` from the time `t` to the time `t'`, to `J'`, and every system of
orientations on one side corresponds to one on the other side. -/
def SignedLink (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X))
    (𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'))
    (C : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop)
    (C' : ∀ x y : ↥(Tα' ∩ Tβ'), WhitneyClass Tα' Tβ' (x : X') y → Prop) (G : Set ↥(Tα ∩ Tβ))
    (G' : Set ↥(Tα' ∩ Tβ')) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X') (T : Set X) (H : X ≃ₜ X')
    (𝒬 : ℝ → Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) (t t' : ℝ) : Prop :=
  ∃ (Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X), Φ '' Tα = Tα' ∧ Φ '' Tβ = Tβ' ∧
    IsIsotopicRel T (H.symm ∘ Φ) ∧ ContinuousOn L (Icc 0 1) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed Tα Tβ (L τ)) ∧ PassesThrough 𝒬 t t' L ∧ L 0 = J ∧
    Intertwines Φ (L 1) J' ∧
    (∀ (x : ↥(Tα ∩ Tβ)) (x' : ↥(Tα' ∩ Tβ')), Φ x = x' → (x ∈ G ↔ x' ∈ G')) ∧
    (∀ o : CoherentOrientation 𝒥 Tα Tβ, ∃ o' : CoherentOrientation 𝒥' Tα' Tβ',
      Correspond C C' G J' Φ L o o') ∧
    ∀ o' : CoherentOrientation 𝒥' Tα' Tβ', ∃ o : CoherentOrientation 𝒥 Tα Tβ,
      Correspond C C' G J' Φ L o o'

/-- Links can be inverted. -/
theorem SignedLink.symm [CompactSpace X] [T2Space X]
    (h : SignedLink 𝒥 𝒥' C C' G G' J J' T H 𝒬 t t') (hT : MapsTo H.symm T' T)
    (hP : ∀ Φ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X, IsIsotopicRel T' (H ∘ Φ) →
      ∀ r, ∀ K ∈ 𝒬 r, carriedPath Φ.symm K ∈ 𝒬' r) :
    SignedLink 𝒥' 𝒥 C' C G' G J' J T' H.symm 𝒬' t' t := by
  obtain ⟨Φ, L, hα, hβ, hiso, hLc, hL, hLP, rfl, hi, hG, h1, h2⟩ := h
  have h0 : carriedPath Φ (L (1 - 0)) = J' := by
    rw [sub_zero]
    exact carriedPath_eq hi
  have hinv : ∀ {x : ↥(Tα ∩ Tβ)} {x' : ↥(Tα' ∩ Tβ')}, Φ.symm x' = x → Φ x = x' := fun {x x'} hx =>
    (congrArg Φ hx).symm.trans (Φ.apply_symm_apply x'.1)
  have hcor : ∀ {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'},
      Correspond C C' G J' Φ L o o' →
        Correspond C' C G' (L 0) Φ.symm (fun τ => carriedPath Φ (L (1 - τ))) o' o :=
    fun {o o'} ho => ⟨ho.1.symm, fun x' hx' y' hy' x y hx hy => by
      show _ = o'.signedCount (carriedPath Φ (L (1 - 0))) _ _ _
      rw [h0]
      exact (ho.2 x ((hG x x' (hinv hx)).2 hx') y ((hG y y' (hinv hy)).2 hy') x' y' (hinv hx)
        (hinv hy)).symm⟩
  have hrev : MapsTo (fun τ : ℝ => 1 - τ) (Icc 0 1) (Icc 0 1) := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hiso' : IsIsotopicRel T' (H ∘ Φ.symm) := by
    refine (congrArg (IsIsotopicRel _) (funext fun y => ?_)).mp
      ((IsIsotopicRel.symm (e := Φ.toEquiv.trans H.symm.toEquiv) hiso).conj H.symm hT)
    exact congrArg (fun z => H (Φ.symm z)) (H.apply_symm_apply y)
  refine ⟨Φ.symm, fun τ => carriedPath Φ (L (1 - τ)), FarFloer.Sutured.image_symm_eq hα,
    FarFloer.Sutured.image_symm_eq hβ, hiso', continuousOn_carriedPath Φ (hLc.comp (by fun_prop)
      hrev) fun τ hτ => (hL _ (hrev hτ)).1, fun τ hτ => (hL _ (hrev hτ)).carried hα hβ,
    hLP.symm (hP Φ.symm hiso'), h0, ?_, fun x' x hx => (hG x x' (hinv hx)).symm,
    fun o' => (h2 o').imp fun o => hcor, fun o => (h1 o).imp fun o' => hcor⟩
  show Intertwines Φ.symm (carriedPath Φ (L (1 - 1))) (L 0)
  rw [sub_self]
  exact (intertwines_carriedPath Φ (L 0)).symm

/-- Links compose. -/
theorem SignedLink.trans (h : SignedLink 𝒥 𝒥' C C' G G' J J' T H 𝒬 t t')
    (h' : SignedLink 𝒥' 𝒥'' C' C'' G' G'' J' J'' T' H' 𝒬' t' t'') (hT : MapsTo H T T')
    (hP : ∀ Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X', IsIsotopicRel T (H.symm ∘ Φ) →
      ∀ r, ∀ K ∈ 𝒬' r, carriedPath Φ.symm K ∈ 𝒬 r) :
    SignedLink 𝒥 𝒥'' C C'' G G'' J J'' T (H.trans H') 𝒬 t t'' := by
  obtain ⟨Φ, L, hα, hβ, hiso, hLc, hL, hLP, rfl, hi, hG, h1, h2⟩ := h
  obtain ⟨Ψ, L', hα', hβ', hiso', hLc', hL', hLP', h0, hi', hG', h1', h2'⟩ := h'
  have hcor : ∀ {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
      {o'' : CoherentOrientation 𝒥'' Tα'' Tβ''}, Correspond C C' G J' Φ L o o' →
      Correspond C' C'' G' J'' Ψ L' o' o'' →
        Correspond C C'' G J'' (Φ.trans Ψ) (joinedPath Φ L L') o o'' := fun {o o' o''} ho ho' =>
    ⟨ho.1.trans ho'.1 h0, fun x hx y hy x'' y'' hx'' hy'' => by
      let x' := intersectionImage hα hβ x
      let y' := intersectionImage hα hβ y
      rw [joinedPath_zero, ho'.2 x' ((hG x x' rfl).1 hx) y' ((hG y y' rfl).1 hy) x'' y'' hx'' hy'',
        h0, ho.2 x hx y hy x' y' rfl rfl]⟩
  have hi₀ : Intertwines Φ (L 1) (L' 0) := h0 ▸ hi
  refine ⟨Φ.trans Ψ, joinedPath Φ L L', ?_, ?_, ?_,
    continuousOn_joinedPath hi₀ hLc hLc' fun τ hτ => (hL' τ hτ).1,
    isFormTamed_joinedPath hα hβ hi₀ hL hL', hLP.trans hLP' (hP Φ hiso), joinedPath_zero,
    intertwines_joinedPath hi', fun x x'' hx => ?_, fun o => ?_, fun o'' => ?_⟩
  · exact (image_comp Ψ Φ Tα).trans (hα ▸ hα')
  · exact (image_comp Ψ Φ Tβ).trans (hβ ▸ hβ')
  · refine (congrArg (IsIsotopicRel _) (funext fun x => ?_)).mp ((hiso'.conj H hT).comp hiso)
    exact congrArg (fun z => H.symm (H'.symm (Ψ z))) (H.apply_symm_apply (Φ x))
  · exact (hG x (intersectionImage hα hβ x) rfl).trans (hG' _ x'' hx)
  · obtain ⟨o', ho⟩ := h1 o
    exact (h1' o').imp fun o'' => hcor ho
  · obtain ⟨o', ho⟩ := h2' o''
    exact (h2 o').imp fun o h => hcor h ho

end Links

end FurtherProofs.ContactClass

end
