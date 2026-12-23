/-
The classes of triangle maps are natural for diffeomorphisms that carry the circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SideHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CarriedMulti

/-!
# Changes of carried circles

A diffeomorphism that carries the circles of the families of one multi-diagram, in any order, to
those of another one carries the classes of the triangle maps of changes of circles.

## Main results

* `FurtherProofs.FloerNaturality.IsCarriedMulti.upper_comp_hom`: changes of the upper circles.
* `FurtherProofs.FloerNaturality.IsCarriedMulti.lower_comp_hom`: changes of the lower circles.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (rightProduct leftProduct)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M M' : MultiDiagram N} {Φ : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M'.Surface}
  (hΦ : IsOrientationPreservingOn Φ univ) (h : IsCarriedMulti M M' id Φ)

namespace IsCarriedMulti

include hΦ h in
/-- Two of the families. -/
theorem pair {i j : Fin N} (hij : i ≠ j) :
    IsCarriedDiagram (M.pair i j hij) (M'.pair i j hij) Φ where
  one := h.one
  one' := h.one'
  orientation := hΦ
  basepoint := h.w
  lower := h.curve i
  upper := h.curve j

include h in
/-- The circles are carried to any marked surface. -/
theorem marked (Y : MarkedSurface M'.Surface) :
    IsCarriedMulti M (markedMulti M' Y) id (Φ.trans Y.map) where
  surjective := surjective_id
  genus := h.genus
  one := h.one
  one' := h.one'
  curve i := by
    have e := congrArg (fun s : Set (Set M'.Surface) => (Y.map '' ·) '' s) (h.curve i)
    simp only [← range_comp] at e
    simp only [comp_def, ← range_comp] at e ⊢
    exact e
  w m m' := congrArg Y.map (h.w m m')

/-- The generators over a marked surface. -/
theorem eq_markedPoint {Y : MarkedSurface M'.Surface} {i j : Fin N} (hij : i ≠ j)
    {x : M.Generator i j} {y : (markedMulti M' Y).Generator i j}
    (hx : Carries (Φ.trans Y.map) x.1 y.1) :
    markedPoint M' Y i j ((h.pair hΦ hij).generatorEquiv x) = y := by
  obtain ⟨p, σ, hp, hy⟩ :=
    (h.pair hΦ hij).carries_iff.2 (Eq.refl ((h.pair hΦ hij).generatorEquiv x))
  refine Subtype.ext (Carries.unique (h := Φ.trans Y.map) ⟨p, σ, hp, ?_⟩ hx)
  exact (symmetricMap_mk Y.map _).symm.trans (congrArg _ hy)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin M.k} {m' : Fin M'.k} {f : Flavour}

/-- The classes of the maps of a rule are carried along when one of the maps is. -/
theorem rule_comp_hom {a b a' b' : Fin N} {hab : a ≠ b} {hab' : a' ≠ b'}
    {S₀ : Set (M.Generator a b)} {S₁ : Set (M.Generator a' b')}
    {S₀' : Set (M'.Generator a b)} {S₁' : Set (M'.Generator a' b')}
    (hS₀ : ∀ x ∈ S₀, (h.pair hΦ hab).generatorEquiv x ∈ S₀')
    (hS₁ : ∀ x ∈ S₁, (h.pair hΦ hab').generatorEquiv x ∈ S₁') {hk : M.k = 1} {hk' : M'.k = 1}
    {hd : IsDiscSetting (M.pair a b hab) f S₀} {hd₁ : IsDiscSetting (M.pair a' b' hab') f S₁}
    {hd' : IsDiscSetting (M'.pair a b hab) f S₀'} {hd₁' : IsDiscSetting (M'.pair a' b' hab') f S₁'}
    {V V'} {g : PathMaps hab hab' m f S₀ S₁} {g' : PathMaps hab hab' m' f S₀' S₁'}
    (hg : IsRuleHom m V hk hd hd₁ g) (hg' : IsRuleHom m' V' hk' hd' hd₁' g')
    {Y : MarkedSurface M'.Surface} {r₀ : PathDatum (D := M'.pair a b hab) S₀' Y}
    {q₀ : PathDatum (D := M'.pair a' b' hab') S₁' Y} {Δ Δ' φ φ'}
    (hr : (markedData (D := M.pair a b hab) (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y)
      (Δ.pairData a b hab)).IsPath ((h.pair hΦ hab).datum hS₀ r₀).2.1)
    (hq : (markedData (D := M.pair a' b' hab') (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y)
      (Δ.pairData a' b' hab')).IsPath ((h.pair hΦ hab').datum hS₁ q₀).2.1)
    (hφ : V (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y) Δ ((h.pair hΦ hab).datum hS₀ r₀).2.1
      ((h.pair hΦ hab').datum hS₁ q₀).2.1 φ)
    (hr' : (markedData (D := M'.pair a b hab) Y (Δ'.pairData a b hab)).IsPath r₀.2.1)
    (hq' : (markedData (D := M'.pair a' b' hab') Y (Δ'.pairData a' b' hab')).IsPath q₀.2.1)
    (hφ' : V' Y Δ' r₀.2.1 q₀.2.1 φ')
    (hcomm : φ' ∘ₗ chainsOn (ZMod 2) f.levels ((h.pair hΦ hab).member hS₀) =
      chainsOn (ZMod 2) f.levels ((h.pair hΦ hab').member hS₁) ∘ₗ φ)
    (r : PathDatum (D := M'.pair a b hab) S₀' Y) (q : PathDatum (D := M'.pair a' b' hab') S₁' Y) :
    g (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y) ((h.pair hΦ hab).datum hS₀ r)
        ((h.pair hΦ hab').datum hS₁ q) ≫ (h.pair hΦ hab').hom hS₁ m f m' hd₁.closed q =
      (h.pair hΦ hab).hom hS₀ m f m' hd.closed r ≫ g' Y r q := by
  obtain ⟨h₁, e₁⟩ := hg.eq_homMk hr hq hφ
  obtain ⟨h₂, e₂⟩ := hg'.eq_homMk hr' hq' hφ'
  have key : g (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y) ((h.pair hΦ hab).datum hS₀ r₀)
        ((h.pair hΦ hab').datum hS₁ q₀) ≫ (h.pair hΦ hab').hom hS₁ m f m' hd₁.closed q₀ =
      (h.pair hΦ hab).hom hS₀ m f m' hd.closed r₀ ≫ g' Y r₀ q₀ := by
    rw [e₁, e₂]
    refine (VariableComplex.homMk_comp _ _).trans (Eq.trans ?_
      (VariableComplex.homMk_comp _ _).symm)
    congr 1
    exact hcomm.symm
  rw [← hg.conj_eq _ ((h.pair hΦ hab).datum hS₀ r₀) _ ((h.pair hΦ hab').datum hS₁ q₀),
    ← hg'.conj_eq r r₀ q q₀]
  exact ((CommSq.mk ((h.pair hΦ hab).pathIso_comp_hom hS₀ hd.closed hd hd' r r₀)).horiz_comp
    ((CommSq.mk key).horiz_comp
      ⟨(h.pair hΦ hab').pathIso_comp_hom hS₁ hd₁.closed hd₁ hd₁' q₀ q⟩)).w

variable {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (M.Generator a b)}
  {S' : ∀ a b : Fin N, Set (M'.Generator a b)}
  (H : IsSideSetting M m f T T' S) (H' : IsSideSetting M' m' f T T' S') {i j l : Fin N}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

section Upper

variable (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T')
  (hS : ∀ x ∈ S i j, (h.pair hΦ hij).generatorEquiv x ∈ S' i j)
  (hS₁ : ∀ x ∈ S i l, (h.pair hΦ hil).generatorEquiv x ∈ S' i l)
  {hk : M.k = 1} {hk' : M'.k = 1} {hd : IsDiscSetting (M.pair i j hij) f (S i j)}
  {hd₁ : IsDiscSetting (M.pair i l hil) f (S i l)}
  {hd' : IsDiscSetting (M'.pair i j hij) f (S' i j)}
  {hd₁' : IsDiscSetting (M'.pair i l hil) f (S' i l)}
  {g : PathMaps hij hil m f (S i j) (S i l)} {g' : PathMaps hij hil m' f (S' i j) (S' i l)}
  (hg : IsRuleHom m (IsUpperRule hjl m f S) hk hd hd₁ g)
  (hg' : IsRuleHom m' (IsUpperRule hjl m' f S') hk' hd' hd₁' g')

include H H' hi hj hl hg hg'

/-- **Changes of the upper circles** are carried along. -/
theorem upper_comp_hom {Y : MarkedSurface M'.Surface}
    (r : PathDatum (D := M'.pair i j hij) (S' i j) Y)
    (q : PathDatum (D := M'.pair i l hil) (S' i l) Y) :
    g (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y) ((h.pair hΦ hij).datum hS r)
        ((h.pair hΦ hil).datum hS₁ q) ≫ (h.pair hΦ hil).hom hS₁ m f m' hd₁.closed q =
      (h.pair hΦ hij).hom hS m f m' hd.closed r ≫ g' Y r q := by
  obtain ⟨Δ'⟩ := nonempty_multiAnalyticData M'
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Y Δ') hij
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Y Δ') hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Y Δ') hil
  obtain ⟨θ, hθ⟩ := (H'.marked Y).upper.exists_isTopGenerator H'.one hjl hj hl hV
  obtain ⟨J, K, rfl, rfl, rfl, hK⟩ := exists_isRegularFamily_of_isPath hij hjl hil hP.path hV.path
    hR.path
  obtain ⟨Δ, e, he, hreg, hrule⟩ := (h.marked Y).exists_data (M₁ := markedMulti M' Y)
    (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y).isOrientationPreservingOn (markedMultiData Y Δ')
  have hP' := hreg i j hij hij _ hP
  have hR' := hreg i l hil hil _ hR
  have hup := (hrule i j l hij hjl m m' f S J K hK).1 hjl θ hV hθ
  have hup' : IsUpperRule hjl m' f S' Y Δ' (J i j) (J i l) (levelMap (fun (x : S' i j)
      (v : S' i l) => rightProduct (D := markedMulti M' Y) m' K θ (markedPoint M' Y i j x)
        (markedPoint M' Y i l v)) f.levels) :=
    ⟨_, isUpperMap_rightProduct (D := markedMulti M' Y) hij hjl hK hθ hV,
      isReadOn_levelMap fun _ _ _ => rfl⟩
  refine h.rule_comp_hom hΦ hS hS₁ hg hg' (r₀ := ⟨_, lowPathOf (S' i j) hP⟩)
    (q₀ := ⟨_, lowPathOf (S' i l) hR⟩) (lowPathOf (S i j) hP').2.1 (lowPathOf (S i l) hR').2.1 hup.1
    (lowPathOf (S' i j) hP).2.1 (lowPathOf (S' i l) hR).2.1 hup' ?_ r q
  refine levelMap_comp_chainsOn_of_injective ((h.pair hΦ hil).injective_member hS₁)
    (fun x v n => ?_) fun x z hz n => ?_
  · rw [← h.eq_markedPoint hΦ hij (he i j x), ← h.eq_markedPoint hΦ hil (he i l v)]
    rfl
  · by_contra hne
    obtain ⟨v, hv, ev⟩ := (h.pair hΦ hil).exists_of_notMem_range hS₁ hz
    obtain ⟨y, hy, hψ⟩ := hup.2 x v n (by
      rw [← h.eq_markedPoint hΦ hij (he i j x), ← h.eq_markedPoint hΦ hil (he i l v), ev]
      exact hne)
    exact hv ((H.mem_upper i hi j hj l hl hjl y hy x v hψ).1 x.2)

end Upper

section Lower

variable (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T')
  (hS : ∀ x ∈ S j l, (h.pair hΦ hjl).generatorEquiv x ∈ S' j l)
  (hS₁ : ∀ x ∈ S i l, (h.pair hΦ hil).generatorEquiv x ∈ S' i l)
  {hk : M.k = 1} {hk' : M'.k = 1} {hd : IsDiscSetting (M.pair j l hjl) f (S j l)}
  {hd₁ : IsDiscSetting (M.pair i l hil) f (S i l)}
  {hd' : IsDiscSetting (M'.pair j l hjl) f (S' j l)}
  {hd₁' : IsDiscSetting (M'.pair i l hil) f (S' i l)}
  {g : PathMaps hjl hil m f (S j l) (S i l)} {g' : PathMaps hjl hil m' f (S' j l) (S' i l)}
  (hg : IsRuleHom m (IsLowerRule hij m f S) hk hd hd₁ g)
  (hg' : IsRuleHom m' (IsLowerRule hij m' f S') hk' hd' hd₁' g')

include H H' hi hj hl hg hg'

/-- **Changes of the lower circles** are carried along. -/
theorem lower_comp_hom {Y : MarkedSurface M'.Surface}
    (r : PathDatum (D := M'.pair j l hjl) (S' j l) Y)
    (q : PathDatum (D := M'.pair i l hil) (S' i l) Y) :
    g (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y) ((h.pair hΦ hjl).datum hS r)
        ((h.pair hΦ hil).datum hS₁ q) ≫ (h.pair hΦ hil).hom hS₁ m f m' hd₁.closed q =
      (h.pair hΦ hjl).hom hS m f m' hd.closed r ≫ g' Y r q := by
  obtain ⟨Δ'⟩ := nonempty_multiAnalyticData M'
  obtain ⟨V, hV⟩ := exists_regularPath (markedMultiData Y Δ') hij
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Y Δ') hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Y Δ') hil
  obtain ⟨θ, hθ⟩ := (H'.marked Y).lower.exists_isTopGenerator H'.one hij hi hj hV
  obtain ⟨J, K, rfl, rfl, rfl, hK⟩ := exists_isRegularFamily_of_isPath hij hjl hil hV.path hP.path
    hR.path
  obtain ⟨Δ, e, he, hreg, hrule⟩ := (h.marked Y).exists_data (M₁ := markedMulti M' Y)
    (markedThrough ⟨M'.Surface, Φ, hΦ⟩ Y).isOrientationPreservingOn (markedMultiData Y Δ')
  have hP' := hreg j l hjl hjl _ hP
  have hR' := hreg i l hil hil _ hR
  have hlow := (hrule i j l hij hjl m m' f S J K hK).2 hij θ hV hθ
  have hlow' : IsLowerRule hij m' f S' Y Δ' (J j l) (J i l) (levelMap (fun (x : S' j l)
      (v : S' i l) => leftProduct (D := markedMulti M' Y) m' K θ (markedPoint M' Y j l x)
        (markedPoint M' Y i l v)) f.levels) :=
    ⟨_, isLowerMap_leftProduct (D := markedMulti M' Y) hij hjl hK hθ hV,
      isReadOn_levelMap fun _ _ _ => rfl⟩
  refine h.rule_comp_hom hΦ hS hS₁ hg hg' (r₀ := ⟨_, lowPathOf (S' j l) hP⟩)
    (q₀ := ⟨_, lowPathOf (S' i l) hR⟩) (lowPathOf (S j l) hP').2.1 (lowPathOf (S i l) hR').2.1
    hlow.1 (lowPathOf (S' j l) hP).2.1 (lowPathOf (S' i l) hR).2.1 hlow' ?_ r q
  refine levelMap_comp_chainsOn_of_injective ((h.pair hΦ hil).injective_member hS₁)
    (fun x v n => ?_) fun x z hz n => ?_
  · rw [← h.eq_markedPoint hΦ hjl (he j l x), ← h.eq_markedPoint hΦ hil (he i l v)]
    rfl
  · by_contra hne
    obtain ⟨v, hv, ev⟩ := (h.pair hΦ hil).exists_of_notMem_range hS₁ hz
    obtain ⟨y, hy, hψ⟩ := hlow.2 x v n (by
      rw [← h.eq_markedPoint hΦ hjl (he j l x), ← h.eq_markedPoint hΦ hil (he i l v), ev]
      exact hne)
    exact hv ((H.mem_lower i hi j hj l hl hij y hy x v hψ).1 x.2)

end Lower

end IsCarriedMulti

end FurtherProofs.FloerNaturality
