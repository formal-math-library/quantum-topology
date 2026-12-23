/-
Triangle maps are natural for continuation maps at all three vertices.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.RestrictedCounts

/-!
# Continuation maps at the vertices of triangles

Counts of triangles for two triples of regular paths at the vertices are related by the counts of
the strips of three joinings of the paths.  So a triangle map with a cycle in the corner commutes up
to homotopy with continuation maps of the outer pairs, when the cycle is moved too.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleCount.square_right`: a cycle at the second vertex.
* `FurtherProofs.FloerNaturality.IsTriangleCount.square_left`: a cycle at the first vertex.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs HasFlavour)
open FloerTheory.TriangleEdges (cornerSum convolve_subtype)
open FloerAnalysis.FlavourLevels (convolve restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {Δ : MultiAnalyticData D} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {m : Fin D.k} {f₁ f₂ f : Flavour} {S₁ : Set (D.Generator i j)}
  {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)} (hp : 2 < p) (hp' : p ≠ ⊤)

section Discs

variable {a b : Fin N} {hab : a ≠ b} {S : Set (D.Generator a b)}
  (h : IsDiscSetting (D.pair a b hab) f S) (hk : D.k = 1)

include h hk hp hp'

/-- The discs of a regular path act in the flavour. -/
theorem IsDiscSetting.hasFlavour_discs {P : D.PathOn} (hP : Δ.IsRegularPath p a b hab P) :
    HasFlavour f (restrictCoeff (discs m P) S S) :=
  hasFlavour_setCount (D := D.pair a b hab) (A := Δ.pairData a b hab) hk m hp hp' h.closed h.strong
    hP.path (isLowRegular_of_isRegularPath hP S)

variable {P P' : D.PathOn} {A : ℝ → D.PathOn} {T : ℝ}
  (hA : IsLowRegularJoining (Δ.pairData a b hab) p S A P P' T)

include hA

/-- The strips of a joining act in the flavour. -/
theorem IsDiscSetting.hasFlavour_strips : HasFlavour f (restrictCoeff (strips m A) S S) :=
  hasFlavour_stripCount (D := D.pair a b hab) hk m hp hp' h.closed h.strong hA

/-- The map of a joining is a chain map. -/
theorem IsDiscSetting.isEquivariantChainMap_strips :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (restrictCoeff (discs m P) S S) f.levels)
      (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (restrictCoeff (discs m P') S S) f.levels)
      (levelMap (restrictCoeff (strips m A) S S) f.levels) := by
  obtain ⟨g, hg, -⟩ := hA.exists_bijective_inducesOnHomology hk m hp hp' h.closed f h.antichain
    h.strong
  exact ⟨hg.2.1, hg.1⟩

end Discs

variable {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

include hp hp' in
/-- Regular paths at the vertices are a setting for triangles. -/
theorem IsProductSetting.isTriangleSetting (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃)
    {J : Fin N → Fin N → D.PathOn} (hP : Δ.IsRegularPath p i j hij (J i j))
    (hQ : Δ.IsRegularPath p j l hjl (J j l)) (hR : Δ.IsRegularPath p i l hil (J i l)) :
    IsTriangleSetting Δ J S₁ S₂ S₃ where
  ne := H.ne
  one := H.one
  path₁ := hP.path
  path₂ := hQ.path
  path₃ := hR.path
  positive₁ := hasPositiveIndexOn_of_isLowRegular hp hp' hij hP.path H.fst.closed
    (isLowRegular_of_isRegularPath hP S₁)
  positive₂ := hasPositiveIndexOn_of_isLowRegular hp hp' hjl hQ.path H.snd.closed
    (isLowRegular_of_isRegularPath hQ S₂)
  positive₃ := hasPositiveIndexOn_of_isLowRegular hp hp' hil hR.path H.top.closed
    (isLowRegular_of_isRegularPath hR S₃)
  triangles := H.triangles

variable {P P' Q Q' R R' : D.PathOn}
  (hP : Δ.IsRegularPath p i j hij P) (hP' : Δ.IsRegularPath p i j hij P')
  (hQ : Δ.IsRegularPath p j l hjl Q) (hQ' : Δ.IsRegularPath p j l hjl Q')
  (hR : Δ.IsRegularPath p i l hil R) (hR' : Δ.IsRegularPath p i l hil R')
  {c c' : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
  (hc : IsTriangleCount Δ p m (trianglePaths i l P Q R) S₁ S₂ S₃ c)
  (hc' : IsTriangleCount Δ p m (trianglePaths i l P' Q' R') S₁ S₂ S₃ c')
  {A B C : ℝ → D.PathOn} {T₁ T₂ T₃ : ℝ}
  (hA : IsLowRegularJoining (Δ.pairData i j hij) p S₁ A P P' T₁)
  (hB : IsLowRegularJoining (Δ.pairData j l hjl) p S₂ B Q Q' T₂)
  (hC : IsLowRegularJoining (Δ.pairData i l hil) p S₃ C R R' T₃)

include hp hp' hP hP' hQ hQ' hR hR' hc hc' hA hB hC

/-- The strips of joinings at the three vertices take one product to the other one. -/
theorem IsTriangleCount.exists_square (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃) :
    (∃ h : S₁ → S₂ → S₃ → ℤ → ZMod 2, HasProductFlavour f h ∧ ∀ (x : S₁) (y : S₂) (v : S₃) n,
      convolve (fun (x : S₁) (v : S₃) => c x y v) (restrictCoeff (strips m C) S₃ S₃) x v n +
        convolve (restrictCoeff (strips m B) S₂ S₂) (fun (y : S₂) (v : S₃) => convolve
          (restrictCoeff (strips m A) S₁ S₁) (fun (x : S₁) (v : S₃) => c' x y v) x v) y v n +
        productBoundary (restrictCoeff (discs m P) S₁ S₁) (restrictCoeff (discs m Q) S₂ S₂)
          (restrictCoeff (discs m R') S₃ S₃) h x y v n = 0) ∧
    ∃ h : S₁ → S₂ → S₃ → ℤ → ZMod 2, HasProductFlavour f h ∧ ∀ (x : S₁) (y : S₂) (v : S₃) n,
      convolve (fun (x : S₁) (v : S₃) => c x y v) (restrictCoeff (strips m C) S₃ S₃) x v n +
        convolve (restrictCoeff (strips m A) S₁ S₁) (fun (x : S₁) (v : S₃) => convolve
          (restrictCoeff (strips m B) S₂ S₂) (fun (y : S₂) (v : S₃) => c' x y v) y v) x v n +
        productBoundary (restrictCoeff (discs m P) S₁ S₁) (restrictCoeff (discs m Q) S₂ S₂)
          (restrictCoeff (discs m R') S₃ S₃) h x y v n = 0 := by
  have e₁ := fun P Q R : D.PathOn => trianglePaths_fst (i := i) P Q R hjl
  have e₂ := fun P Q R : D.PathOn => trianglePaths_snd (l := l) P Q R hij
  have e₃ := fun P Q R : D.PathOn => trianglePaths_top (i := i) (l := l) P Q R
  have hset : ∀ {P Q R : D.PathOn}, Δ.IsRegularPath p i j hij P → Δ.IsRegularPath p j l hjl Q →
      Δ.IsRegularPath p i l hil R → IsTriangleSetting Δ (trianglePaths i l P Q R) S₁ S₂ S₃ :=
    fun {P Q R} hP hQ hR => H.isTriangleSetting hp hp' (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃])
  -- strips at the top vertex
  have h₁ := (hc.splice_top (J' := trianglePaths i l P Q R') (hset hP hQ hR) hp hp'
    (by rw [e₁, e₁]) (by rw [e₂, e₂]) (S := C) (T := T₃) (by rwa [e₃, e₃])).1
  -- strips at the first and second vertex
  have h₂ := hc'.splice_fst (J' := trianglePaths i l P Q' R') (hset hP' hQ' hR') hp hp'
    (by rw [e₂, e₂]) (by rw [e₃, e₃]) (S := A) (T := T₁) (by rwa [e₁, e₁])
  have h₃ := h₂.splice_snd (J' := trianglePaths i l P Q R') (hset hP hQ' hR') hp hp'
    (by rw [e₁, e₁]) (by rw [e₃, e₃]) (S := B) (T := T₂) (by rwa [e₂, e₂])
  have h₂' := hc'.splice_snd (J' := trianglePaths i l P' Q R') (hset hP' hQ' hR') hp hp'
    (by rw [e₁, e₁]) (by rw [e₃, e₃]) (S := B) (T := T₂) (by rwa [e₂, e₂])
  have h₃' := h₂'.splice_fst (J' := trianglePaths i l P Q R') (hset hP' hQ hR') hp hp'
    (by rw [e₂, e₂]) (by rw [e₃, e₃]) (S := A) (T := T₁) (by rwa [e₁, e₁])
  obtain ⟨h, hh, he⟩ := h₁.exists_homotopy H hp hp' (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃]) h₃
  obtain ⟨h', hh', he'⟩ := h₁.exists_homotopy H hp hp' (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃]) h₃'
  rw [e₁, e₂, e₃] at he he'
  have r₁ := respectsBlock_strips m A fun {v v'} φ => H.fst.closed v v' ⟨φ⟩
  have r₂ := respectsBlock_strips m B fun {v v'} φ => H.snd.closed v v' ⟨φ⟩
  have r₃ := respectsBlock_strips m C fun {v v'} φ => H.top.closed v v' ⟨φ⟩
  have t₃ : ∀ (x : S₁) (y : S₂) (v : S₃) n,
      convolve (fun (x : S₁) (v : S₃) => c x y v) (restrictCoeff (strips m C) S₃ S₃) x v n =
        convolve (fun x v => c x y v) (strips m C) x.1 v.1 n := fun x y v n =>
    (convolve_subtype (G := S₃) (a := fun x v => c x y v) (b := strips m C) x.1 v.1
      (fun q hq => .inr fun k => r₃.eq_zero_of_notMem k hq v.2) n).symm
  refine ⟨⟨h, hh, fun x y v n => ?_⟩, h', hh', fun x y v n => ?_⟩
  · rw [t₃, convolve_convolve_restrict r₁ r₂ c']
    exact he x y v n
  · rw [t₃, convolve_convolve_restrict (t := fun y x v => c' x y v) r₂ r₁]
    exact he' x y v n

/-- **Triangle maps with a cycle at the second vertex** are natural for continuation maps: the cycle
`θ` is taken to a cycle that is homologous to `θ'`. -/
theorem IsTriangleCount.square_right (H : IsProductSetting D m f .minus f S₁ S₂ S₃)
    {θ θ' : S₂ × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : levelDifferential (restrictCoeff (discs m Q) S₂ S₂) (Iic 0) θ = 0)
    (hθ' : levelDifferential (restrictCoeff (discs m Q') S₂ S₂) (Iic 0) θ' = 0)
    (hθθ' : levelMap (restrictCoeff (strips m B) S₂ S₂) (Iic 0) θ - θ' ∈
      LinearMap.range (levelDifferential (restrictCoeff (discs m Q') S₂ S₂) (Iic 0))) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S₁ f.levels)
      (levelDifferential (restrictCoeff (discs m P) S₁ S₁) f.levels)
      (lowerLevel (ZMod 2) S₃ f.levels)
      (levelDifferential (restrictCoeff (discs m R') S₃ S₃) f.levels)
      (levelMap (restrictCoeff (strips m C) S₃ S₃) f.levels ∘ₗ
        levelMap (cornerSum (fun (x : S₁) (y : S₂) (v : S₃) => c x y v) θ) f.levels)
      (levelMap (cornerSum (fun (x : S₁) (y : S₂) (v : S₃) => c' x y v) θ') f.levels ∘ₗ
        levelMap (restrictCoeff (strips m A) S₁ S₁) f.levels) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨⟨h, hh, he⟩, -⟩ := hc.exists_square hp hp' hP hP' hQ hQ' hR hR' hc' hA hB hC H
  have e₁ := fun P Q R : D.PathOn => trianglePaths_fst (i := i) P Q R hjl
  have e₂ := fun P Q R : D.PathOn => trianglePaths_snd (l := l) P Q R hij
  have e₃ := fun P Q R : D.PathOn => trianglePaths_top (i := i) (l := l) P Q R
  have ec := hc.productBoundary_eq_zero H hp hp' (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃])
  have ec' := hc'.productBoundary_eq_zero H hp hp' (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃])
  rw [e₁, e₂, e₃] at ec ec'
  exact areEquivariantlyHomotopic_square (H.fst.hasFlavour_discs hp hp' H.one hP)
    (H.snd.hasFlavour_discs hp hp' H.one hQ) (H.top.hasFlavour_discs hp hp' H.one hR)
    (H.fst.hasFlavour_discs hp hp' H.one hP') (H.snd.hasFlavour_discs hp hp' H.one hQ')
    (H.top.hasFlavour_discs hp hp' H.one hR') (hc.hasProductFlavour H) ec (hc'.hasProductFlavour H)
    ec' (H.fst.hasFlavour_strips hp hp' H.one hA) (H.snd.hasFlavour_strips hp hp' H.one hB)
    (H.top.hasFlavour_strips hp hp' H.one hC) (H.fst.isEquivariantChainMap_strips hp hp' H.one hA)
    (H.top.isEquivariantChainMap_strips hp hp' H.one hC) hh he hθ hθ' hθθ'

/-- **Triangle maps with a cycle at the first vertex** are natural for continuation maps: the cycle
`θ` is taken to a cycle that is homologous to `θ'`. -/
theorem IsTriangleCount.square_left (H : IsProductSetting D m .minus f f S₁ S₂ S₃)
    {θ θ' : S₁ × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : levelDifferential (restrictCoeff (discs m P) S₁ S₁) (Iic 0) θ = 0)
    (hθ' : levelDifferential (restrictCoeff (discs m P') S₁ S₁) (Iic 0) θ' = 0)
    (hθθ' : levelMap (restrictCoeff (strips m A) S₁ S₁) (Iic 0) θ - θ' ∈
      LinearMap.range (levelDifferential (restrictCoeff (discs m P') S₁ S₁) (Iic 0))) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S₂ f.levels)
      (levelDifferential (restrictCoeff (discs m Q) S₂ S₂) f.levels)
      (lowerLevel (ZMod 2) S₃ f.levels)
      (levelDifferential (restrictCoeff (discs m R') S₃ S₃) f.levels)
      (levelMap (restrictCoeff (strips m C) S₃ S₃) f.levels ∘ₗ
        levelMap (cornerSum (fun (y : S₂) (x : S₁) (v : S₃) => c x y v) θ) f.levels)
      (levelMap (cornerSum (fun (y : S₂) (x : S₁) (v : S₃) => c' x y v) θ') f.levels ∘ₗ
        levelMap (restrictCoeff (strips m B) S₂ S₂) f.levels) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair j l hjl).finite_generator
  have := (D.pair i l hil).finite_generator
  obtain ⟨-, h, hh, he⟩ := hc.exists_square hp hp' hP hP' hQ hQ' hR hR' hc' hA hB hC H
  have e₁ := fun P Q R : D.PathOn => trianglePaths_fst (i := i) P Q R hjl
  have e₂ := fun P Q R : D.PathOn => trianglePaths_snd (l := l) P Q R hij
  have e₃ := fun P Q R : D.PathOn => trianglePaths_top (i := i) (l := l) P Q R
  have ec := hc.productBoundary_eq_zero H hp hp' (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃])
  have ec' := hc'.productBoundary_eq_zero H hp hp' (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₃])
  rw [e₁, e₂, e₃] at ec ec'
  exact areEquivariantlyHomotopic_square (H.snd.hasFlavour_discs hp hp' H.one hQ)
    (H.fst.hasFlavour_discs hp hp' H.one hP) (H.top.hasFlavour_discs hp hp' H.one hR)
    (H.snd.hasFlavour_discs hp hp' H.one hQ') (H.fst.hasFlavour_discs hp hp' H.one hP')
    (H.top.hasFlavour_discs hp hp' H.one hR') (hc.hasProductFlavour H).swap
    (fun y x v n => (productBoundary_swap _ _ _ _ x y v n).trans (ec x y v n))
    (hc'.hasProductFlavour H).swap
    (fun y x v n => (productBoundary_swap _ _ _ _ x y v n).trans (ec' x y v n))
    (H.snd.hasFlavour_strips hp hp' H.one hB) (H.fst.hasFlavour_strips hp hp' H.one hA)
    (H.top.hasFlavour_strips hp hp' H.one hC) (H.snd.isEquivariantChainMap_strips hp hp' H.one hB)
    (H.top.isEquivariantChainMap_strips hp hp' H.one hC) hh.swap
    (fun y x v n => (congrArg (_ + ·) (productBoundary_swap _ _ _ h x y v n)).trans (he x y v n))
    hθ hθ' hθθ'

end FurtherProofs.FloerNaturality
