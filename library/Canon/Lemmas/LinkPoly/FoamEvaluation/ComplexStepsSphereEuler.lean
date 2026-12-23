/-
The Euler characteristic of the sphere of two successive membranes.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsSphere

/-!
# The Euler characteristic of the sphere of two membranes

The sphere has two membranes and eight walls, twelve corners at three heights and twenty rims.

* `GlFoam.eulerChar_stepSphere`: its Euler characteristic is two.
-/

namespace GlFoam

open Triangulation

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {P : Fin 4 → ℝ × ℝ} (h₁ : IsSquareStep Γ₀ Γ₁ P)
  (h₂ : IsSquareStep Γ₁ Γ₂ P) (F : FoamBetween PlaneWeb.empty Γ₀)
  (G : FoamBetween Γ₂ PlaneWeb.empty) {N : ℕ} {p q : Fin N}
  (c : Colouring N (twoStepFoam h₁ h₂ F G).toFoam)
  (hp : (firstStepColouring h₁ h₂ F G c).pigments (membraneFan Γ₀ Γ₁ (Sum.inr (Sum.inr ())) 0) =
    {p})
  (hq : (secondStepColouring h₁ h₂ F G c).pigments (membraneFan Γ₁ Γ₂ (Sum.inr (Sum.inr ())) 0) =
    {q})
  (hdir : ∀ a b, ¬ (Γ₀.tail a = Γ₂.head b ∧ Γ₀.head a = Γ₂.tail b))
include hp hq hdir

/-- **The sphere has Euler characteristic two.** -/
theorem eulerChar_stepSphere :
    eulerChar (twoStepFoam h₁ h₂ F G).vertex (stepSphere h₁ h₂ F G) = 2 := by
  classical
  obtain ⟨-, hflow⟩ := pigmentFlow_two_steps h₁ h₂ _ _ (topPigments_firstStepColouring h₁ h₂ F G c)
    hp hq hdir
  have hex : ∀ k, ∃ e, s(Γ₁.tail e, Γ₁.head e) = s(P k, P (k + 1)) := fun k => by
    obtain ⟨e, he, -⟩ := (Γ₁.pigmentFlow_ne_iff _ p q _ _).1 (hflow k).2.1
    exact ⟨e, he⟩
  choose side hside using hex
  have hinj : Function.Injective side := fun a b e => by
    rcases Sym2.eq_iff.1 ((hside a).symm.trans (e ▸ hside b)) with ⟨e₁, -⟩ | ⟨e₁, e₂⟩
    · exact h₁.corner_injective e₁
    · have := h₁.corner_injective e₁
      have := h₁.corner_injective e₂
      omega
  have hS : sideSegments Γ₁ P = Finset.univ.image side := by
    ext e
    simp only [sideSegments, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, Γ₁.eq_of_ends ((hside k).trans hk)⟩,
      fun ⟨k, hk⟩ => ⟨k, hk ▸ (hside k).symm⟩⟩
  let g : Fin 4 × Fin 3 → (ℝ × ℝ) × ℝ := fun v =>
    (P v.1, if v.2 = 0 then 3 / 16 else if v.2 = 1 then 1 / 4 else 3 / 8)
  have hg : Function.Injective g := by
    rintro ⟨a, l⟩ ⟨b, m⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain rfl := h₁.corner_injective e₁
    obtain rfl : l = m := by
      fin_cases l <;> fin_cases m <;> first | rfl | norm_num [Fin.ext_iff] at e₂
    rfl
  have hgv : ∀ a, g (a, 0) = (P a, 3 / 16) ∧ g (a, 1) = (P a, 1 / 4) ∧ g (a, 2) = (P a, 3 / 8) :=
    fun a => ⟨rfl, rfl, rfl⟩
  let corner : MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂ → Fin 4 → (ℝ × ℝ) × ℝ
    | Sum.inl f => fun m => lowerHalf (lowerHalf (upperHalf (fanCorner Γ₀ Γ₁ P f m)))
    | Sum.inr f => fun m => lowerHalf (upperHalf (fanCorner Γ₁ Γ₂ P f m))
  let centre : MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂ → (ℝ × ℝ) × ℝ
    | Sum.inl f => lowerHalf (lowerHalf (upperHalf (fanCentre Γ₀ Γ₁ P f)))
    | Sum.inr f => lowerHalf (upperHalf (fanCentre Γ₁ Γ₂ P f))
  let φ : Bool ⊕ Bool × Fin 4 → MembraneFanIndex Γ₀ Γ₁ ⊕ MembraneFanIndex Γ₁ Γ₂
    | Sum.inl false => Sum.inl (Sum.inr (Sum.inr ()))
    | Sum.inl true => Sum.inr (Sum.inr (Sum.inr ()))
    | Sum.inr (false, k) => Sum.inl (Sum.inr (Sum.inl (side k)))
    | Sum.inr (true, k) => Sum.inr (Sum.inl (side k))
  -- the corners of the fans, over the corners of the quadrilateral at three levels
  let model : Bool ⊕ Bool × Fin 4 → Fin 4 → Fin 4 × Fin 3
    | Sum.inl false => fun m => (m, 0)
    | Sum.inl true => fun m => (m, 2)
    | Sum.inr (false, k) => ![(k, 1), (k + 1, 1), (k + 1, 0), (k, 0)]
    | Sum.inr (true, k) => ![(k, 1), (k + 1, 1), (k + 1, 2), (k, 2)]
  let rim : (Fin 4 → Fin 4 × Fin 3) → Finset (Sym2 (Fin 4 × Fin 3)) :=
    fun μ => Finset.univ.image fun m => s(μ m, μ (m + 1))
  have hmodel : ∀ x, ∃ μ, corner (φ x) = g ∘ μ ∧
      Finset.univ.image μ = Finset.univ.image (model x) ∧ rim μ = rim (model x) := by
    rintro ((_ | _) | ⟨(_ | _), k⟩)
    · exact ⟨model (Sum.inl false),
        funext fun m => by
          norm_num [corner, φ, model, fanCorner, hgv, lowerHalf, upperHalf], rfl, rfl⟩
    · exact ⟨model (Sum.inl true),
        funext fun m => by
          norm_num [corner, φ, model, fanCorner, hgv, lowerHalf, upperHalf], rfl, rfl⟩
    · rcases Sym2.eq_iff.1 (hside k) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨model (Sum.inr (false, k)), funext fun m => by
          fin_cases m <;> norm_num [corner, φ, model, fanCorner, hgv,
            lowerHalf, upperHalf, ha, hb], rfl, rfl⟩
      · refine ⟨![(k + 1, 1), (k, 1), (k, 0), (k + 1, 0)], funext fun m => by
          fin_cases m <;> norm_num [corner, φ, fanCorner, hgv,
            lowerHalf, upperHalf, ha, hb], ?_, ?_⟩ <;>
          clear ha hb <;> revert k <;> decide
    · rcases Sym2.eq_iff.1 (hside k) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine ⟨![(k + 1, 1), (k, 1), (k, 2), (k + 1, 2)], funext fun m => by
          fin_cases m <;> norm_num [corner, φ, fanCorner, hgv,
            lowerHalf, upperHalf, ha, hb], ?_, ?_⟩ <;>
          clear ha hb <;> revert k <;> decide
      · exact ⟨model (Sum.inr (true, k)), funext fun m => by
          fin_cases m <;> norm_num [corner, φ, model, fanCorner, hgv,
            lowerHalf, upperHalf, ha, hb], rfl, rfl⟩
  have hI : sphereFans Γ₀ Γ₁ Γ₂ P = Finset.univ.image φ := by
    ext x
    rcases x with (e | e | u) | (e | e | u) <;> simp [sphereFans, hS, φ, eq_comm]
  have hC : (sphereFans Γ₀ Γ₁ Γ₂ P).biUnion (fun i => Finset.univ.image (corner i)) =
      Finset.univ.image g ∧
      (sphereFans Γ₀ Γ₁ Γ₂ P).biUnion
        (fun i => Finset.univ.image fun m => s(corner i m, corner i (m + 1))) =
        (Finset.univ.biUnion fun x => rim (model x)).image (Sym2.map g) := by
    have hall : (Finset.univ.biUnion fun x => Finset.univ.image (model x)) = Finset.univ := by
      decide
    rw [hI, Finset.image_biUnion, Finset.image_biUnion, Finset.biUnion_image, ← hall,
      Finset.biUnion_image]
    constructor <;> refine Finset.biUnion_congr rfl fun x _ => ?_ <;>
      obtain ⟨μ, h, hc, hr⟩ := hmodel x
    · rw [h, ← hc, Finset.image_image]
    · simp only [h, ← hr, rim, Finset.image_image]
      rfl
  have hin₁ : Function.Injective fun z => lowerHalf (lowerHalf (upperHalf z)) :=
    lowerHalf_injective.comp (lowerHalf_injective.comp upperHalf_injective)
  have hin₂ : Function.Injective fun z => lowerHalf (upperHalf z) :=
    lowerHalf_injective.comp upperHalf_injective
  have hcentre₁ : ∀ x ∈ sphereFans Γ₀ Γ₁ Γ₂ P, ∀ f, x = Sum.inl f →
      (fanCentre Γ₀ Γ₁ P f).2 = 1 / 2 ∨ (fanCentre Γ₀ Γ₁ P f).2 = 3 / 4 := by
    rintro x hx (e | e | u) rfl <;> simp [sphereFans] at hx <;> norm_num [fanCentre]
  have hcentre₂ : ∀ x ∈ sphereFans Γ₀ Γ₁ Γ₂ P, ∀ f, x = Sum.inr f →
      (fanCentre Γ₁ Γ₂ P f).2 = 1 / 2 ∨ (fanCentre Γ₁ Γ₂ P f).2 = 1 / 4 := by
    rintro x hx (e | e | u) rfl <;> simp [sphereFans] at hx <;> norm_num [fanCentre]
  have hlevel₁ : ∀ x ∈ sphereFans Γ₀ Γ₁ Γ₂ P, ∀ f, x = Sum.inl f → ∀ m,
      (fanCorner Γ₀ Γ₁ P f m).2 = 1 / 2 ∨ (fanCorner Γ₀ Γ₁ P f m).2 = 1 := by
    rintro x hx (e | e | u) rfl m <;> simp [sphereFans] at hx <;> fin_cases m <;> simp [fanCorner]
  have hlevel₂ : ∀ x ∈ sphereFans Γ₀ Γ₁ Γ₂ P, ∀ f, x = Sum.inr f → ∀ m,
      (fanCorner Γ₁ Γ₂ P f m).2 = 1 / 2 ∨ (fanCorner Γ₁ Γ₂ P f m).2 = 0 := by
    rintro x hx (e | e | u) rfl m <;> simp [sphereFans] at hx <;> fin_cases m <;> simp [fanCorner]
  rw [stepSphere, eulerChar_fans _ (stepTriangle h₁ h₂ F G) corner centre, hC.1, hC.2,
    Finset.card_image_of_injective _ hg, Finset.card_image_of_injective _ (Sym2.map.injective hg)]
  · have hR : (Finset.univ.biUnion fun x => rim (model x)).card = 20 := by decide
    rw [hR]
    simp [sphereFans, hS, Finset.card_disjSum, Finset.card_image_of_injective _ hinj]
  · intro i _ j
    funext l
    rw [vertex_stepTriangle]
    rcases i with f | f <;> dsimp only <;> rw [membraneVertex_membraneFan] <;>
      obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := (by omega) <;> rfl
  · exact fun i _ i' _ j j' e => stepTriangle_injective h₁ h₂ F G e
  · intro i hi i' hi' e
    have e₂ := congrArg Prod.snd e
    rcases i with f | f <;> rcases i' with f' | f'
    · rw [fanCentre_injective (hin₁ e)]
    · simp [centre, lowerHalf, upperHalf] at e₂
      rcases hcentre₁ _ hi f rfl with a | a <;> rcases hcentre₂ _ hi' f' rfl with b | b <;> linarith
    · simp [centre, lowerHalf, upperHalf] at e₂
      rcases hcentre₂ _ hi f rfl with a | a <;> rcases hcentre₁ _ hi' f' rfl with b | b <;> linarith
    · rw [fanCentre_injective (hin₂ e)]
  · intro i hi i' hi' j e
    have e₂ := congrArg Prod.snd e
    rcases i with f | f <;> rcases i' with f' | f'
    · exact fanCentre_ne_corner h₁ _ _ _ (hin₁ e)
    · simp [centre, corner, lowerHalf, upperHalf] at e₂
      rcases hcentre₁ _ hi f rfl with a | a <;> rcases hlevel₂ _ hi' f' rfl j with b | b <;>
        linarith
    · simp [centre, corner, lowerHalf, upperHalf] at e₂
      rcases hcentre₂ _ hi f rfl with a | a <;> rcases hlevel₁ _ hi' f' rfl j with b | b <;>
        linarith
    · exact fanCentre_ne_corner h₂ _ _ _ (hin₂ e)
  · rintro (f | f) -
    · exact hin₁.comp (fanCorner_injective h₁ f)
    · exact hin₂.comp (fanCorner_injective h₂ f)

end GlFoam
