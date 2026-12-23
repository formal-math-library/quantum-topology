/-
Diffeomorphisms that carry the circles of one pointed diagram to those of another one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.PartCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.AbstractReading

/-!
# Carried diagrams

A diffeomorphism of surfaces may carry the basepoint and the circles of one pointed diagram, in any
order, to those of another one.  Then it carries the generators as well, and the paths of the second
diagram over any marked surface are paths of the first one over the same surface.

## Main definitions

* `FurtherProofs.FloerNaturality.IsCarriedDiagram`: the diffeomorphisms.
* `FurtherProofs.FloerNaturality.IsCarriedDiagram.generatorEquiv`: the generators.
* `FurtherProofs.FloerNaturality.IsCarriedDiagram.datum`: the paths.
* `FurtherProofs.FloerNaturality.IsCarriedDiagram.hom`: the complex of a path of the first diagram
  in that of the same path of the second one.

## Main result

* `FurtherProofs.FloerNaturality.IsCarriedDiagram.mono_hom`: it is a part of the other complex.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {P Q : PointedDiagram}

/-- The diffeomorphism `Φ` preserves the orientation and carries the only basepoint and the circles
of the pointed diagram `P`, in any order, to those of `Q`. -/
structure IsCarriedDiagram (P Q : PointedDiagram)
    (Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) : Prop where
  /-- There is one basepoint. -/
  one : P.k = 1
  /-- There is one basepoint. -/
  one' : Q.k = 1
  /-- The orientation is preserved. -/
  orientation : IsOrientationPreservingOn Φ univ
  /-- The basepoint is carried to the basepoint. -/
  basepoint (m : Fin P.k) (m' : Fin Q.k) : Φ (P.w m) = Q.w m'
  /-- The lower circles. -/
  lower : (range fun i => range (Φ ∘ P.lower i)) = range (range ∘ Q.lower)
  /-- The upper circles. -/
  upper : (range fun i => range (Φ ∘ P.upper i)) = range (range ∘ Q.upper)

namespace IsCarriedDiagram

variable {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} (h : IsCarriedDiagram P Q Φ)
include h

/-- The circles of `Q` are those of `P` in another order. -/
theorem exists_equiv_circles : ∃ π ρ : Fin Q.d ≃ Fin P.d,
    (∀ i, range (Q.lower i) = range (Φ ∘ P.lower (π i))) ∧
      ∀ i, range (Q.upper i) = range (Φ ∘ P.upper (ρ i)) := by
  have key : ∀ {c : Fin P.d → Circle → P.Surface} {c' : Fin Q.d → Circle → Q.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) →
      (range fun i => range (Φ ∘ c i)) = range (range ∘ c') →
        ∃ π : Fin Q.d ≃ Fin P.d, ∀ i, range (c' i) = range (Φ ∘ c (π i)) :=
    fun {c c'} hc hc' e => IsConjugateDiagram.exists_equiv_of_range_eq (fun i j hij => by
      have h1 := (disjoint_image_iff Φ.injective).2 (hc hij)
      rwa [← range_comp, ← range_comp] at h1) (fun i j hij => hc' hij)
      (fun _ => range_nonempty _) (fun _ => range_nonempty _) e.symm
  obtain ⟨π, hπ⟩ := key P.lower_disjoint Q.lower_disjoint h.lower
  obtain ⟨ρ, hρ⟩ := key P.upper_disjoint Q.upper_disjoint h.upper
  exact ⟨π, ρ, hπ, hρ⟩

/-- The numbers of circles are equal. -/
theorem d_eq : Q.d = P.d :=
  let ⟨π, _⟩ := h.exists_equiv_circles
  Fin.equiv_iff_eq.1 ⟨π⟩

/-- **The generators are carried** to those of the other diagram. -/
theorem exists_generatorEquiv :
    ∃ e : P.Generator ≃ Q.Generator, ∀ x y, Carries Φ x.1 y.1 ↔ e x = y := by
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  have hΦ : ∀ {x : SymmetricProductSpace P.Surface P.d} {y : SymmetricProductSpace Q.Surface Q.d},
      Carries Φ x y → Carries Φ.symm y x := fun hx => Carries.symm (h := Φ.toHomeomorph) hx
  have hΦ' : ∀ {x : SymmetricProductSpace P.Surface P.d} {y : SymmetricProductSpace Q.Surface Q.d},
      Carries Φ.symm y x → Carries Φ x y := fun hx => Carries.symm (h := Φ.symm.toHomeomorph) hx
  have h1 : ∀ x : P.Generator, ∃ y : Q.Generator, Carries Φ x.1 y.1 := fun x => by
    obtain ⟨y, hy⟩ := exists_carries_of_eq Φ h.d_eq x.1
    exact ⟨⟨y, mem_torus_of_carries (τ := π) (fun i => ((hπ i).trans (range_comp _ _)).ge) hy x.2.1,
      mem_torus_of_carries (τ := ρ) (fun i => ((hρ i).trans (range_comp _ _)).ge) hy x.2.2⟩, hy⟩
  have hs : ∀ {c : Circle → Q.Surface} {c' : Circle → P.Surface}, range c = range (Φ ∘ c') →
      Φ.symm '' range c ⊆ range c' := by
    rintro c c' e _ ⟨_, ht, rfl⟩
    obtain ⟨t, rfl⟩ := e.le ht
    exact ⟨t, (Φ.symm_apply_apply _).symm⟩
  have h2 : ∀ y : Q.Generator, ∃ x : P.Generator, Carries Φ x.1 y.1 := fun y => by
    obtain ⟨x, hx⟩ := exists_carries_of_eq Φ.symm h.d_eq.symm y.1
    exact ⟨⟨x, mem_torus_of_carries (τ := π.symm) (fun i => hs (by simp [hπ])) hx y.2.1,
      mem_torus_of_carries (τ := ρ.symm) (fun i => hs (by simp [hρ])) hx y.2.2⟩, hΦ' hx⟩
  choose u hu using h1
  choose v hv using h2
  refine ⟨⟨u, v, fun x => Subtype.ext ((hΦ (hv (u x))).unique (hΦ (hu x))),
    fun y => Subtype.ext ((hu (v y)).unique (hv y))⟩, fun x y => ⟨fun hy =>
      Subtype.ext ((hu x).unique hy), ?_⟩⟩
  rintro rfl
  exact hu x

/-- The generators of the one diagram as those of the other one. -/
def generatorEquiv : P.Generator ≃ Q.Generator := h.exists_generatorEquiv.choose

/-- They are the tuples of the images. -/
theorem carries_iff {x : P.Generator} {y : Q.Generator} :
    Carries Φ x.1 y.1 ↔ h.generatorEquiv x = y :=
  h.exists_generatorEquiv.choose_spec x y

/-- The surface of `Q` as a marked surface of `P`. -/
abbrev surface : MarkedSurface P.Surface := ⟨Q.Surface, Φ, h.orientation⟩

/-- Data of `Q` are data of `P`, with the same paths over all marked surfaces. -/
theorem exists_data (A₁ : AnalyticData Q) :
    ∃ A : AnalyticData P,
      (∀ (Y : MarkedSurface Q.Surface) J, (markedData Y A₁).IsPath J →
        (markedData (markedThrough h.surface Y) A).IsPath (castPath (S := Y.Carrier) h.d_eq J)) ∧
      ∀ (c : ℝ → MarkedSurface Q.Surface) J, IsContinuousCurve A₁.nearDiagonal c J →
        IsContinuousCurve A.nearDiagonal (fun t => markedThrough h.surface (c t))
          fun t => castPath (S := (c t).Carrier) h.d_eq (J t) :=
  exists_data_through h.orientation h.d_eq h.lower h.upper
    (fun m => ⟨⟨0, by rw [h.one']; exact one_pos⟩, (h.basepoint m _).symm⟩) A₁

/-- The path over the marked surface is the same. -/
theorem intertwinesPaths {Y : MarkedSurface Q.Surface} (K : (markedDiagram Q Y).target.Path Q.d) :
    IntertwinesPaths (Homeomorph.refl Y.Carrier) (castPath (S := Y.Carrier) h.d_eq K) K :=
  intertwinesPaths_castPath_self h.d_eq K

/-- The generators over the marked surface are the same. -/
theorem carries_markedGenerator (Y : MarkedSurface Q.Surface) {x : P.Generator} {y : Q.Generator}
    (hx : h.generatorEquiv x = y) : Carries (Homeomorph.refl Y.Carrier)
      (markedGenerator P (markedThrough h.surface Y) x).1 (markedGenerator Q Y y).1 := by
  obtain ⟨p, σ, hp, hy⟩ := h.carries_iff.2 hx
  refine ⟨Y.map ∘ Φ ∘ p, σ, ?_, ?_⟩
  · exact (symmetricMap_mk (markedThrough h.surface Y).map p).symm.trans (congrArg _ hp)
  · exact (symmetricMap_mk Y.map _).symm.trans (congrArg _ hy)

variable {S : Set P.Generator} {S' : Set Q.Generator} {Y : MarkedSurface Q.Surface}

/-- **The counts of discs** are the same. -/
theorem markedCount_eq (m : Fin P.k) (m' : Fin Q.k) (K : (markedDiagram Q Y).target.Path Q.d)
    {x y : S} {x' y' : S'} (hx : h.generatorEquiv x = x') (hy : h.generatorEquiv y = y') (n : ℤ) :
    markedCount m S (markedThrough h.surface Y) (castPath (S := Y.Carrier) h.d_eq K) x y n =
      markedCount m' S' Y K x' y' n := by
  obtain ⟨π, ρ, hπ, hρ⟩ := h.exists_equiv_circles
  have e : (markedDiagram P (markedThrough h.surface Y)).w m = (markedDiagram Q Y).w m' :=
    congrArg Y.map (h.basepoint m m')
  have hc : ∀ {c : Circle → P.Surface} {c' : Circle → Q.Surface}, range c' = range (Φ ∘ c) →
      range (Y.map ∘ c') = Homeomorph.refl Y.Carrier '' range (Y.map ∘ Φ ∘ c) := fun {c c'} e => by
    rw [range_comp, e, ← range_comp]
    exact (image_id _).symm
  exact (levelCount_of_carries (S := Y.Carrier) (S' := Y.Carrier) h.d_eq mdifferentiable_id
    mdifferentiable_id (h.intertwinesPaths K) (τ := π) (ρ := ρ) (fun i => hc (hπ i))
    (fun i => hc (hρ i)) (h.carries_markedGenerator Y hx) (h.carries_markedGenerator Y hy) _
    n).symm.trans (congrArg (fun z => levelCount SymmetricProductSpace.mk _ _ z K _ _ n) e)

/-- No discs lead from a closed part to other generators. -/
theorem markedCount_eq_zero (hc : IsClassClosed P S) (m' : Fin Q.k)
    (K : (markedDiagram Q Y).target.Path Q.d) {x y : P.Generator} {x' y' : S'}
    (hx : h.generatorEquiv x = x') (hy : h.generatorEquiv y = y') (hxy : ¬(x ∈ S ↔ y ∈ S)) (n : ℤ) :
    markedCount m' S' Y K x' y' n = 0 :=
  (h.markedCount_eq ⟨0, h.one ▸ one_pos⟩ m' K (S := univ) (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩)
    hx hy n).symm.trans (FurtherProofs.FloerNaturality.markedCount_eq_zero (S := univ)
      (x := ⟨x, trivial⟩) (y := ⟨y, trivial⟩) hc hxy _ n)

variable (hS : ∀ x ∈ S, h.generatorEquiv x ∈ S')

/-- The generators in `S` as generators in `S'`. -/
def member (x : S) : S' := ⟨h.generatorEquiv x, hS x x.2⟩

/-- Different generators stay different. -/
theorem injective_member : Injective (h.member hS) := fun _ _ e =>
  Subtype.ext (h.generatorEquiv.injective (congrArg Subtype.val e))

/-- The other generators. -/
theorem exists_of_notMem_range {z : S'} (hz : z ∉ range (h.member hS)) :
    ∃ y ∉ S, h.generatorEquiv y = z :=
  let ⟨y, hy⟩ := h.generatorEquiv.surjective z.1
  ⟨y, fun h' => hz ⟨⟨y, h'⟩, Subtype.ext hy⟩, hy⟩

variable (m : Fin P.k) (f : Flavour) (m' : Fin Q.k)

/-- The counts for the generators in `S`. -/
theorem markedCount_member (K : (markedDiagram Q Y).target.Path Q.d) (x y : S) (n : ℤ) :
    markedCount m' S' Y K (h.member hS x) (h.member hS y) n =
      markedCount m S (markedThrough h.surface Y) (castPath (S := Y.Carrier) h.d_eq K) x y n :=
  (h.markedCount_eq m m' K (x' := h.member hS x) (y' := h.member hS y) rfl rfl n).symm

variable (hc : IsClassClosed P S) (K : (markedDiagram Q Y).target.Path Q.d)
include hc

/-- No discs lead to the others. -/
theorem markedCount_eq_zero_of_notMem (x : S) {z : S'} (hz : z ∉ range (h.member hS)) (n : ℤ) :
    markedCount m' S' Y K (h.member hS x) z n = 0 ∧
      markedCount m' S' Y K z (h.member hS x) n = 0 := by
  obtain ⟨y, hy, e⟩ := h.exists_of_notMem_range hS hz
  exact ⟨h.markedCount_eq_zero hc m' K (x' := h.member hS x) rfl e (fun e => hy (e.1 x.2)) n,
    h.markedCount_eq_zero hc m' K (y' := h.member hS x) e rfl (fun e => hy (e.2 x.2)) n⟩

/-- **The complex of the path** of `P` on the generators in `S` is a part of that of `Q` on the
generators in `S'`. -/
theorem isEquivariantChainMap_chainsOn :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels) (levelDifferential (markedCount m S
        (markedThrough h.surface Y) (castPath (S := Y.Carrier) h.d_eq K)) f.levels)
      (lowerLevel (ZMod 2) S' f.levels) (levelDifferential (markedCount m' S' Y K) f.levels)
      (chainsOn (ZMod 2) f.levels (h.member hS)) :=
  ⟨(lowerLevel_comp_chainsOn _).symm, (levelMap_comp_chainsOn_of_injective (h.injective_member hS)
    (h.markedCount_member hS m m' K) fun x _ hz n =>
      (h.markedCount_eq_zero_of_notMem hS m' hc K x hz n).1).symm⟩

/-- The projection to this part is a chain map. -/
theorem isEquivariantChainMap_partOn :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S' f.levels)
      (levelDifferential (markedCount m' S' Y K) f.levels)
      (lowerLevel (ZMod 2) S f.levels) (levelDifferential (markedCount m S
        (markedThrough h.surface Y) (castPath (S := Y.Carrier) h.d_eq K)) f.levels)
      (partOn (ZMod 2) f.levels (h.injective_member hS)) :=
  ⟨partOn_comp_lowerLevel _, levelMap_comp_partOn (h.injective_member hS) (h.injective_member hS)
    (h.markedCount_member hS m m' K)
    (fun x _ hz n => (h.markedCount_eq_zero_of_notMem hS m' hc K x hz n).1)
    fun _ hz x n => (h.markedCount_eq_zero_of_notMem hS m' hc K x hz n).2⟩

omit hc
variable [Fact (1 ≤ (3 : ℝ≥0∞))] (r : PathDatum S' Y)

/-- The paths of `Q` over a marked surface as paths of `P`. -/
def datum : PathDatum S (markedThrough h.surface Y) :=
  ⟨(h.exists_data r.1).choose, castPath (S := Y.Carrier) h.d_eq r.2.1,
    (h.exists_data r.1).choose_spec.1 Y _ r.2.2.1, isLowRegular_through h.orientation h.d_eq h.lower
      h.upper (fun x hx => ⟨_, hS x hx, h.carries_iff.2 rfl⟩) r.2.2.2⟩

include hc

/-- The complex of the path of `P` in that of `Q`. -/
def hom : lowComplex m f S (markedThrough h.surface Y) (h.datum hS r).2.1 ⟶
    lowComplex m' f S' Y r.2.1 :=
  VariableComplex.homMk (C := lowComplex m f S (markedThrough h.surface Y) (h.datum hS r).2.1)
    (C' := lowComplex m' f S' Y r.2.1) _ (h.isEquivariantChainMap_chainsOn hS m f m' hc r.2.1)

/-- It is a part that splits off. -/
theorem mono_hom : Mono (h.hom hS m f m' hc r) := by
  have hp := partOn_comp_chainsOn (R := ZMod 2) (L := f.levels) (h.injective_member hS)
  refine mono_of_mono_fac (h := 𝟙 _) (Eq.trans (VariableComplex.homMk_comp
    (h.isEquivariantChainMap_chainsOn hS m f m' hc r.2.1)
      (h.isEquivariantChainMap_partOn hS m f m' hc r.2.1)) ?_)
  refine (VariableComplex.homMk_eq_iff _ .id).2 ?_
  rw [hp]
  exact IsEquivariantChainMap.id.homotopic

end IsCarriedDiagram

end FurtherProofs.FloerNaturality
