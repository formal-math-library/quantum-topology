/-
Combinations of sl2 foams whose surfaces evaluate to zero.
-/
import Canon.Lemmas.Bicategory.PresentedPathEnds
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Closing
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Vanishing
import Canon.Lemmas.LinkPoly.FoamEvaluation.SpecialVectors

/-!
# The universal construction

If the surface of a combination of elementary foams evaluates to zero however it is closed off, the
combination evaluates to zero in all colourings. For any two colourings with the same ends there is
a web that closes off the ladders and extends the colourings, and the colour vectors of foams into
and out of it span all functions on its colourings.

* `FoamCat.Sl2.evaluation_apply_eq_zero`: the entry of two families of heights.
* `FoamCat.Sl2.evaluation_eq_zero_of_surfaceValues`: the evaluation in all colourings.
* `FoamCat.Sl2.localRelation_iff_surfaceValues`: the local relations.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {u v : List (Rung m)} {p q : Rows m} {H₀ H : ℤ × ℤ →₀ ℤ} {c : Cell m}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- If the surface of a combination evaluates to zero however it is closed off, so does the
combination between any two colourings that agree outside the ladders. -/
theorem evaluation_apply_eq_zero {θ : Polynomial ℤ →+* K}
    (hθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1))
    (h0 : φ (X 0) + φ (X 1) = 0) (h : (c, fun _ _ => 0) ∈ surfaceValues ℓ p q H₀ H)
    {b₀ : HeightFamily H₀ 2} {b : HeightFamily H 2} (hb : IsOutside m p.length b₀.1 b.1) :
    Colouring.evaluation (dotVar φ) c (single (rowPath b₀.1 p 0) 1) (rowPath b.1 q 0) = 0 := by
  classical
  obtain ⟨g, hg⟩ := exists_gauge 2
  have hφ' := injective_of_ne hφ
  set δ := φ (X 0) - φ (X 1)
  have hδ : δ ≠ 0 := sub_ne_zero.2 hφ
  have hu := fun (H : ℤ × ℤ →₀ ℤ) (b : HeightFamily H 2) => hg.isSpecialUnit hφ' b
  -- the entries vanish for all foams into the lower web
  have h₁ : ∀ A : FoamBetween PlaneWeb.empty (web H₀),
      Colouring.evaluation (dotVar φ) c (foamVector φ g A p b.1) (rowPath b.1 q 0) = 0 :=
    fun A => by
    have hspan := span_family_eq_top ((hasIntegralSplitting_web 2 H).span_eq_top hφ').2
      (fun b => (hu H b).inv.2) (v' := fun G b => specialValue φ
        (colourCovector 2 G (familyColouring H b.1) / g H b)) fun G b _ =>
      (congrArg (specialValue φ) (div_eq_mul_inv _ _)).trans
        (specialValue_mul (colourCovector_mem_specialisable hφ' G _) (hu H b).inv.1)
    let L : (HeightFamily H 2 → K) →ₗ[K] K := ∑ b, (Colouring.evaluation (dotVar φ) c
      (foamVector φ g A p b.1) (rowPath b.1 q 0) * (rowGauge δ b.1 q 0)⁻¹) • LinearMap.proj b
    have hL : L = 0 := LinearMap.ext_on_range hspan fun G => by
      have := map_surfaceValue hθ hφ h0 hg h A G
      rw [map_zero] at this
      simpa [L, mul_assoc] using this.symm
    have := DFunLike.congr_fun hL (Pi.single b 1)
    simpa [L, Pi.single_apply, rowGauge_ne_zero hδ] using this
  -- so for all functions on the colourings of the lower web
  have hspan := span_family_eq_top ((hasIntegralSplitting_web 2 H₀).span_eq_top hφ').1
    (fun b => (hu H₀ b).2) (v' := fun F b => specialValue φ
      (colourVector 2 F (familyColouring H₀ b.1) * g H₀ b)) fun F b _ =>
    specialValue_mul (colourVector_mem_specialisable hφ' F _) (hu H₀ b).1
  let P : (HeightFamily H₀ 2 → K) →ₗ[K] (List (Colouring m) →₀ K) := ∑ a : HeightFamily H₀ 2,
    if IsOutside m p.length b.1 a.1 then
      rowGauge δ a.1 p 0 • Finsupp.lsingle (rowPath a.1 p 0) ∘ₗ LinearMap.proj a else 0
  have hP : ∀ F : FoamBetween PlaneWeb.empty (web H₀), P (fun b => specialValue φ
      (colourVector 2 F (familyColouring H₀ b.1) * g H₀ b)) = foamVector φ g F p b.1 := fun F => by
    rw [foamVector, pathVector, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs
    · simp [mul_comm]
      rfl
    · rfl
  have hL : Finsupp.lapply (rowPath b.1 q 0) ∘ₗ Colouring.evaluation (dotVar φ) c ∘ₗ P = 0 :=
    LinearMap.ext_on_range hspan fun F => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hP]
      exact h₁ F
  have := DFunLike.congr_fun hL (Pi.single b₀ (rowGauge δ b₀.1 p 0)⁻¹)
  have hb' : IsOutside m p.length b.1 b₀.1 := fun x i j hij => (hb x i j hij).symm
  have hP' : P (Pi.single b₀ (rowGauge δ b₀.1 p 0)⁻¹) = single (rowPath b₀.1 p 0) 1 := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single b₀ (fun a _ ha => ?_) fun h =>
      absurd (Finset.mem_univ _) h, if_pos hb']
    · simp [rowGauge_ne_zero hδ]
    · split_ifs <;> simp [ha]
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hP'] at this

/-- The evaluation keeps the ends of colourings. -/
theorem ends_of_evaluation_ne_zero {x : Bool → K} (hx : x false ≠ x true)
    (hc : c ∈ foamCells (some ℓ) u v) {s t : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) u s)
    (ht : Colouring.evaluation x c (single s 1) t ≠ 0) :
    IsPath Colouring.fits Colouring.rungMove (some ℓ) v t ∧ t.head? = s.head? ∧
      t.getLast? = s.getLast? := by
  have hmem := pathOp_mem_ends Colouring.fits_step Colouring.genOp_mem (loc := Colouring.genOp x) hc
    (Finsupp.single_mem_supported K (1 : K) (show s ∈ {s' | _ ∧ _ ∧ _} from ⟨hs, rfl, rfl⟩))
  have e := DFunLike.congr_fun (scale_pathOp Colouring.fits_step Colouring.genOp_mem
    (fun g _ => Colouring.scale_genOp hx g) hc (Finsupp.single_mem_supported K (1 : K) hs)) t
  rw [scale_single, map_smul, scale_apply, Finsupp.smul_apply, smul_eq_mul] at e
  refine (Finsupp.mem_supported K _).1 hmem (Finsupp.mem_support_iff.2 fun h => ?_)
  rw [h, mul_zero] at e
  exact mul_ne_zero (chainWeight_ne_zero (fun l c d _ => Colouring.gauge_ne_zero hx l c d) hs.1) ht
    e.symm

/-- **The universal construction.** A combination of elementary foams whose surface evaluates to
zero however it is closed off evaluates to zero in all colourings. -/
theorem evaluation_eq_zero_of_surfaceValues (hc : c ∈ foamCells (some ℓ) u v)
    (h : ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ) ψ, p.reduceOption = u → q.reduceOption = v →
      (c, ψ) ∈ surfaceValues ℓ p q H₀ H → ψ = 0) {s : List (Colouring m)}
    (hs : IsPath Colouring.fits Colouring.rungMove (some ℓ) u s) :
    Colouring.evaluation Colouring.genericVar c (single s 1) = 0 := by
  ext t
  by_contra hne
  obtain ⟨ht, h₁, h₂⟩ := ends_of_evaluation_ne_zero Colouring.genericVar_ne hc hs hne
  obtain ⟨K, hK⟩ := exists_mem_surfaceValues_of_mem_foamCells hc
  obtain ⟨p, q, H₀, H, b₀, b, hp, hq, hl, hn, hp', hq', ha, hb, rfl, rfl⟩ :=
    exists_closing hs ht h₁.symm h₂.symm K
  obtain ⟨ψ, hψ⟩ := hK p q H₀ H hp hq hl hn hp' hq' ha
  obtain rfl := h p q H₀ H ψ hp hq hψ
  let θ : Polynomial ℤ →+* RatFunc ℚ :=
    (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
  let φ : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ :=
    θ.comp (MvPolynomial.aeval ![Polynomial.X, -Polynomial.X]).toRingHom
  have hθ : θ Polynomial.X = RatFunc.X := by simp [θ]
  have h₀ : φ (X 0) = RatFunc.X := by simp [φ, hθ]
  have h₁ : φ (X 1) = -RatFunc.X := by simp [φ, hθ]
  have hd : dotVar φ = Colouring.genericVar := funext fun p => by
    cases p
    · exact congrArg Neg.neg h₀
    · exact (congrArg Neg.neg h₁).trans (neg_neg _)
  rw [← hd] at hne
  refine hne (evaluation_apply_eq_zero (θ := θ) (fun _ => rfl) (fun e => Colouring.genericVar_ne ?_)
    (by rw [h₀, h₁, add_neg_cancel]) hψ hb)
  rw [← hd]
  exact congrArg Neg.neg e

/-- **Local relations are the kernel of the universal construction**: the homogeneous combinations
whose surfaces evaluate to zero however they are closed off. -/
theorem localRelation_iff_surfaceValues (hc : c ∈ foamCells (some ℓ) u v)
    (hd : ∃ d, c ∈ PreCell.homogeneousPart ℤ Gen.degree d) :
    LocalRelation (some ℓ) u v c ↔ ∀ (p q : Rows m) (H₀ H : ℤ × ℤ →₀ ℤ) ψ, p.reduceOption = u →
      q.reduceOption = v → (c, ψ) ∈ surfaceValues ℓ p q H₀ H → ψ = 0 := by
  constructor
  · rintro h p q H₀ H ψ rfl rfl hψ
    exact surfaceValues_eq_zero hψ (mem_ideal_of_mem (Or.inr (Or.inl h)) hc)
  · exact fun h => ⟨c, hc, hd, fun s hs => evaluation_eq_zero_of_surfaceValues hc h hs,
      FurtherTheory.PresentedBaseChange.toRing_int c⟩

end FoamCat.Sl2
