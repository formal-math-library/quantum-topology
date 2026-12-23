/-
Triangle maps with a top generator in a corner, preceded and followed by continuation maps.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Families

/-!
# Triangle maps and continuation maps

The triangles of two families of circles with a top generator in their corner give maps for all
paths at the other two vertices.  Preceded and followed by continuation maps these are again such
maps, so that paths that are regular in low index only can be exchanged for regular ones.

## Main results

* `FurtherProofs.FloerNaturality.IsUpperMap.comp_comp_joining`,
  `FurtherProofs.FloerNaturality.IsLowerMap.comp_comp_joining`: the composites.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (HasFlavour convolve_cornerSum_left
  convolve_cornerSum_right)
open FloerTheory.TriangleEdges (cornerSum convolve_subtype)
open FloerAnalysis.FlavourLevels (restrictCoeff convolve RespectsBlock)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Maps with a chain in the corner, preceded and followed by maps that respect the sets of
generators. -/
theorem levelMap_comp_cornerSum_comp {R G₁ G₂ G₃ : Type*} [CommRing R] [Finite G₁] [Finite G₂]
    [Finite G₃] {f : Flavour} {S₁ : Set G₁} {S₃ : Set G₃} {a : G₁ → G₁ → ℤ → R}
    {b : G₃ → G₃ → ℤ → R} {c : G₁ → G₂ → G₃ → ℤ → R} {θ : G₂ × ↥(Iic (0 : ℤ)) →₀ R}
    (ha : RespectsBlock a S₁ S₁) (hb : RespectsBlock b S₃ S₃)
    (fa : HasFlavour f (restrictCoeff a S₁ S₁)) (fb : HasFlavour f (restrictCoeff b S₃ S₃))
    (hc : HasProductFlavour f fun (x : S₁) y (v : S₃) => c x y v) :
    levelMap (restrictCoeff b S₃ S₃) f.levels ∘ₗ
        levelMap (cornerSum (fun (x : S₁) y (v : S₃) => c x y v) θ) f.levels ∘ₗ
          levelMap (restrictCoeff a S₁ S₁) f.levels =
      levelMap (cornerSum (fun (x : S₁) y (v : S₃) =>
        convolve a (fun x v => convolve (fun x v => c x y v) b x v) x v) θ) f.levels := by
  have s₁ : convolve (cornerSum (fun (x : S₁) y (v : S₃) => c x y v) θ) (restrictCoeff b S₃ S₃) =
      cornerSum (fun (x : S₁) y (v : S₃) => convolve (fun x v => c x y v) b x v) θ :=
    funext₃ fun x v n => (convolve_cornerSum_left (fun x y v n hn => hc.neg (x, y) v n hn) fb.neg θ
      x v n).trans (Finsupp.sum_congr fun y _ => congrArg (_ * ·)
        (convolve_subtype (G := S₃) (a := fun x v => c x y.1 v) (b := b) x.1 v.1
          (fun q hq => .inr fun k => hb.eq_zero_of_notMem k hq v.2) _).symm)
  have s₂ : convolve (restrictCoeff a S₁ S₁)
        (cornerSum (fun (x : S₁) y (v : S₃) => convolve (fun x v => c x y v) b x v) θ) =
      cornerSum (fun (x : S₁) y (v : S₃) =>
        convolve a (fun x v => convolve (fun x v => c x y v) b x v) x v) θ :=
    funext₃ fun x v n => (convolve_cornerSum_right fa.neg
      (fun _ _ _ _ => FlavourLevels.convolve_of_neg _ _ _ _) θ x v n).trans
        (Finsupp.sum_congr fun y _ => congrArg (_ * ·) (convolve_subtype (G := S₁) (a := a)
          (b := fun x v => convolve (fun x v => c x y.1 v) b x v) x.1 v.1
          (fun q hq => .inl fun k => ha.eq_zero_of_mem k x.2 hq) _).symm)
  have fc := hc.cornerSum θ
  rw [← LinearMap.comp_assoc, fc.levelMap_comp fb, fa.levelMap_comp (fc.convolve fb), s₁, s₂]

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {m : Fin D.k} {f : Flavour} {i j l : Fin N} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
  {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
  {P P' Q Q' R R' : D.PathOn} {A B C : ℝ → D.PathOn} {T T' : ℝ}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Paths that are regular in low index at the vertices are a setting for triangles. -/
theorem IsProductSetting.isTriangleSetting_of_low {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {f₁ f₂ : Flavour} (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃)
    (hP : (Δ.pairData i j hij).IsPath P) (hP' : IsLowRegular (D := D.pair i j hij) p S₁ P)
    (hQ : (Δ.pairData j l hjl).IsPath Q) (hQ' : IsLowRegular (D := D.pair j l hjl) p S₂ Q)
    (hR : (Δ.pairData i l hil).IsPath R) (hR' : IsLowRegular (D := D.pair i l hil) p S₃ R) :
    IsTriangleSetting Δ (trianglePaths i l P Q R) S₁ S₂ S₃ where
  ne := H.ne
  one := H.one
  path₁ := by
    rw [trianglePaths_fst _ _ _ hjl]
    exact hP
  path₂ := by
    rw [trianglePaths_snd _ _ _ hij]
    exact hQ
  path₃ := by
    rw [trianglePaths_top]
    exact hR
  positive₁ := by
    rw [trianglePaths_fst _ _ _ hjl]
    exact hasPositiveIndexOn_of_isLowRegular hp hp' hij hP H.fst.closed hP'
  positive₂ := by
    rw [trianglePaths_snd _ _ _ hij]
    exact hasPositiveIndexOn_of_isLowRegular hp hp' hjl hQ H.snd.closed hQ'
  positive₃ := by
    rw [trianglePaths_top]
    exact hasPositiveIndexOn_of_isLowRegular hp hp' hil hR H.top.closed hR'
  triangles := H.triangles

/-- **Triangle maps with a top generator at the second vertex**, preceded and followed by
continuation maps. -/
theorem IsUpperMap.comp_comp_joining
    (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)
    (hA : IsLowRegularJoining (Δ.pairData i j hij) 3 S₁ A P' P T)
    (hC : IsLowRegularJoining (Δ.pairData i l hil) 3 S₃ C R R' T')
    {φ : (S₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) :
    IsUpperMap Δ m f hjl P' R' (joiningMap m f S₃ C ∘ₗ φ ∘ₗ joiningMap m f S₁ A) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨Q, θ, c, hQ, hθ, hc, rfl⟩ := hφ
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have e₁ := fun P Q R : D.PathOn => trianglePaths_fst (i := i) P Q R hjl
  have e₂ := fun P Q R : D.PathOn => trianglePaths_snd (l := l) P Q R hij
  have e₃ := fun P Q R : D.PathOn => trianglePaths_top (i := i) (l := l) P Q R
  have hset := H.isTriangleSetting_of_low (hij := hij) (hjl := hjl) (hil := hil) hp hp'
    hA.isPath_top hA.top hQ.path (isLowRegular_of_isRegularPath hQ _) hC.isPath_bot hC.bot
  obtain ⟨h₁, hset₁⟩ := hc.splice_top (J' := trianglePaths i l P Q R') hset hp hp'
    (by rw [e₁, e₁]) (by rw [e₂, e₂]) (S := C) (T := T') (by rwa [e₃, e₃])
  have h₂ := h₁.splice_fst (J' := trianglePaths i l P' Q R') hset₁ hp hp'
    (by rw [e₂, e₂]) (by rw [e₃, e₃]) (S := A) (T := T) (by rwa [e₁, e₁])
  exact ⟨Q, θ, _, hQ, hθ, h₂, levelMap_comp_cornerSum_comp
    (c := fun x (y : torsionGenerators D m j l) v => c x y v)
    (respectsBlock_strips m A fun {v v'} φ => H.fst.closed v v' ⟨φ⟩)
    (respectsBlock_strips m C fun {v v'} φ => H.top.closed v v' ⟨φ⟩)
    (H.fst.hasFlavour_strips hp hp' H.one hA) (H.top.hasFlavour_strips hp hp' H.one hC)
    (hc.hasProductFlavour H)⟩

/-- **Triangle maps with a top generator at the first vertex**, preceded and followed by
continuation maps. -/
theorem IsLowerMap.comp_comp_joining
    (H : IsProductSetting D m .minus f f (torsionGenerators D m i j) S₂ S₃)
    (hB : IsLowRegularJoining (Δ.pairData j l hjl) 3 S₂ B Q' Q T)
    (hC : IsLowRegularJoining (Δ.pairData i l hil) 3 S₃ C R R' T')
    {φ : (S₂ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S₃ × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hij Q R φ) :
    IsLowerMap Δ m f hij Q' R' (joiningMap m f S₃ C ∘ₗ φ ∘ₗ joiningMap m f S₂ B) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨P, θ, c, hP, hθ, hc, rfl⟩ := hφ
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have e₁ := fun P Q R : D.PathOn => trianglePaths_fst (i := i) P Q R hjl
  have e₂ := fun P Q R : D.PathOn => trianglePaths_snd (l := l) P Q R hij
  have e₃ := fun P Q R : D.PathOn => trianglePaths_top (i := i) (l := l) P Q R
  have hset := H.isTriangleSetting_of_low (hij := hij) (hjl := hjl) (hil := hil) hp hp'
    hP.path (isLowRegular_of_isRegularPath hP _) hB.isPath_top hB.top hC.isPath_bot hC.bot
  obtain ⟨h₁, hset₁⟩ := hc.splice_top (J' := trianglePaths i l P Q R') hset hp hp'
    (by rw [e₁, e₁]) (by rw [e₂, e₂]) (S := C) (T := T') (by rwa [e₃, e₃])
  have h₂ := h₁.splice_snd (J' := trianglePaths i l P Q' R') hset₁ hp hp'
    (by rw [e₁, e₁]) (by rw [e₃, e₃]) (S := B) (T := T) (by rwa [e₂, e₂])
  exact ⟨P, θ, _, hP, hθ, h₂, levelMap_comp_cornerSum_comp
    (c := fun y (x : torsionGenerators D m i j) v => c x y v)
    (respectsBlock_strips m B fun {v v'} φ => H.snd.closed v v' ⟨φ⟩)
    (respectsBlock_strips m C fun {v v'} φ => H.top.closed v v' ⟨φ⟩)
    (H.snd.hasFlavour_strips hp hp' H.one hB) (H.top.hasFlavour_strips hp hp' H.one hC)
    (hc.hasProductFlavour H).swap⟩

end FurtherProofs.FloerNaturality
