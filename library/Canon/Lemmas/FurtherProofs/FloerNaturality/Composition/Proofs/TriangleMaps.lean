/-
Maps of complexes that count triangles with a given path at the top vertex.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Composition.Proofs.TriangleHomotopy

/-!
# Triangle maps and continuation

At a corner that is a cycle the triangles of a regular family give a map of complexes.  Followed by
the map of a regular joining of the path at the top vertex it is again such a map, for the other end
of the joining.  Two of them with the same regular path at the top vertex are chain homotopic.

## Main definitions

* `FurtherProofs.FloerNaturality.withTop`: other paths at the top vertex.
* `FurtherProofs.FloerNaturality.IsTriangleCorner`: what the paths, generators and corner satisfy.
* `FurtherProofs.FloerNaturality.IsTriangleMap`: the maps that count triangles.

## Main results

* `FurtherProofs.FloerNaturality.IsTriangleMap.comp_strips`: followed by a continuation map.
* `FurtherProofs.FloerNaturality.IsTriangleMap.homotopic`: two maps are homotopic.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles HasFlavour)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (convolve HasDomainAntichain IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The paths `J` with the path `P` for the pair `(i, l)`. -/
def withTop (J : Fin N → Fin N → D.PathOn) (i l : Fin N) (P : D.PathOn) : Fin N → Fin N → D.PathOn :=
  Function.update J i (Function.update (J i) l P)

@[simp]
theorem withTop_self (J : Fin N → Fin N → D.PathOn) (P : D.PathOn) : withTop J i l P i l = P := by
  simp [withTop]

theorem withTop_left (J : Fin N → Fin N → D.PathOn) (P : D.PathOn) (hjl : j ≠ l) :
    withTop J i l P i j = J i j := by
  simp [withTop, hjl]

theorem withTop_right (J : Fin N → Fin N → D.PathOn) (P : D.PathOn) (hij : i ≠ j) :
    withTop J i l P j l = J j l := by
  simp [withTop, hij.symm]

/-- The discs of low index of a regular path are regular. -/
theorem isLowRegular_of_isRegularPath {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : Fin N} {hab : a ≠ b} {P : D.PathOn} (hP : Δ.IsRegularPath p a b hab P)
    (G : Set (D.Generator a b)) : IsLowRegular (D := D.pair a b hab) p G P :=
  fun x _ y _ _ _ _ _ u hu hne =>
    hP.regular hP.path x y u ⟨hu.2.choose, hu.2.choose_spec.2⟩ hne

/-- The paths at the first two vertices are regular, the sets of generators are closed with
antichains of domains, and the corner `θ` is a cycle in every multiplicity.  For a flavour with
negative levels the non-negative classes of triangles at `θ` of one index have finitely many
multiplicities. -/
structure IsTriangleCorner (Δ : MultiAnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : Fin D.k)
    (f : Flavour) (J : Fin N → Fin N → D.PathOn) (G₁ : Set (D.Generator i j))
    (G₂ : Set (D.Generator j l)) (G₃ : Set (D.Generator i l)) (θ : D.Generator j l) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) : Prop where
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The path at the first vertex. -/
  fst : Δ.IsRegularPath p i j hij (J i j)
  /-- The path at the second vertex. -/
  snd : Δ.IsRegularPath p j l hjl (J j l)
  /-- The domains at the first vertex. -/
  antichain₁ : HasDomainAntichain (D.pair i j hij) G₁
  /-- The generators at the first vertex. -/
  closed₁ : IsClassClosed (D.pair i j hij) G₁
  /-- The domains at the second vertex. -/
  antichain₂ : HasDomainAntichain (D.pair j l hjl) G₂
  /-- The generators at the second vertex. -/
  closed₂ : IsClassClosed (D.pair j l hjl) G₂
  /-- The domains at the top vertex. -/
  antichain₃ : HasDomainAntichain (D.pair i l hil) G₃
  /-- The generators at the top vertex. -/
  closed₃ : IsClassClosed (D.pair i l hil) G₃
  /-- The domains of triangles. -/
  triangles : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v
  /-- The corner is one of the generators. -/
  mem : θ ∈ G₂
  /-- The corner is a cycle. -/
  cycle : ∀ y k, discs m (J j l) θ y k = 0
  /-- The multiplicities of triangles. -/
  finite : (-1 : ℤ) ∈ f.levels → ∀ μ, ∀ x ∈ G₁, ∀ v ∈ G₃, {n | ∃ ψ : D.TriClass x θ v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ∧
    IsTriangleMultiplicity (D.w m) ψ n ∧
    ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k}.Finite

/-- The map `φ` of the complexes of the flavour `f` counts, up to each multiplicity, the triangles
with the corner `θ` of regular families with the path `P` at the top vertex. -/
def IsTriangleMap (Δ : MultiAnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : Fin D.k) (f : Flavour)
    (J : Fin N → Fin N → D.PathOn) (G₁ : Set (D.Generator i j)) (G₂ : Set (D.Generator j l))
    (G₃ : Set (D.Generator i l)) (θ : D.Generator j l) (P : D.PathOn)
    (φ : (G₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2)) : Prop :=
  ∃ c, IsTriangleCount Δ p m (withTop J i l P) G₁ G₂ G₃ c ∧
    φ = levelMap (restrictCoeff (fun x v => c x θ v) G₁ G₃) f.levels

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Fin D.k} {f : Flavour}
  {J : Fin N → Fin N → D.PathOn} {G₁ : Set (D.Generator i j)} {G₂ : Set (D.Generator j l)}
  {G₃ : Set (D.Generator i l)} {θ : D.Generator j l} {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

/-- A number of triangles that is not zero has a class. -/
theorem exists_class_of_triangles_ne_zero {Jij Jjl Jil : D.PathOn} {T : ℝ} {K : D.FamilyOn}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jij Jjl Jil T K) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} {n : ℤ} (hne : triangles m K x y v n ≠ 0) : ∃ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k := by
  obtain ⟨u, ψ, hμ, hn, hu⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by
    show ((ncard _ : ℕ) : ZMod 2) = 0
    rw [h0, Nat.cast_zero])
  exact ⟨ψ, (hμ 0).2 rfl, (hn n).2 rfl, fun q hq k hk =>
    (Δ.multiplicity_nonneg_of_triangle hK hu hq hk).1⟩

/-- The counts at the corner give a map in the flavour. -/
theorem IsTriangleCorner.hasFlavour (H : IsTriangleCorner Δ p m f J G₁ G₂ G₃ θ hij hjl hil)
    {J' : Fin N → Fin N → D.PathOn}
    {c : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
    (hc : IsTriangleCount Δ p m J' G₁ G₂ G₃ c) :
    HasFlavour f (restrictCoeff (fun x v => c x θ v) G₁ G₃) := by
  have key : ∀ (x : G₁) (v : G₃) n, c x θ v n ≠ 0 → ∃ ψ : D.TriClass x.1 θ v.1,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsTriangleMultiplicity (D.w m) ψ n ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, ∀ k, IsTriangleMultiplicity q ψ k → 0 ≤ k := by
    intro x v n hne
    obtain ⟨K, ⟨-, T, -, hK⟩, he⟩ := hc n.toNat
    rw [← he x x.2 θ H.mem v v.2 n (Int.self_le_toNat n)] at hne
    exact exists_class_of_triangles_ne_zero hK hne
  refine ⟨fun x v n hn => ?_, fun hm x v => (H.finite hm 0 x x.2 v v.2).subset fun n hn =>
    key x v n hn⟩
  by_contra hne
  obtain ⟨ψ, -, hψ, h0⟩ := key x v n hne
  exact hn.not_ge (h0 _ (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) n hψ)

/-- **Triangles followed by a continuation map.** -/
theorem IsTriangleMap.comp_strips (H : IsTriangleCorner Δ p m f J G₁ G₂ G₃ θ hij hjl hil)
    (hp : 2 < p) (hp' : p ≠ ⊤) {P P' : D.PathOn}
    {φ : (G₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2)}
    (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ) {S : ℝ → D.PathOn} {T : ℝ}
    (hS : IsLowRegularJoining (Δ.pairData i l hil) p G₃ S P P' T)
    (hf : HasFlavour f (restrictCoeff (strips m S) G₃ G₃)) :
    IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P'
      (levelMap (restrictCoeff (strips m S) G₃ G₃) f.levels ∘ₗ φ) := by
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨c, hc, rfl⟩ := hφ
  refine ⟨_, hc.splice (J' := withTop J i l P') (S := S) (T := T) H.one hij hjl hil hp hp'
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ H.closed₃ H.triangles, ?_⟩
  · rw [withTop_left J P hjl]
    exact H.fst.path
  · rw [withTop_right J P hij]
    exact H.snd.path
  · rw [withTop_left J P hjl, withTop_left J P' hjl]
  · rw [withTop_right J P hij, withTop_right J P' hij]
  · rwa [withTop_self, withTop_self]
  · rw [withTop_left J P hjl]
    exact hasPositiveIndexOn_of_isLowRegular hp hp' hij H.fst.path H.closed₁
      (isLowRegular_of_isRegularPath H.fst G₁)
  · rw [withTop_right J P hij]
    exact hasPositiveIndexOn_of_isLowRegular hp hp' hjl H.snd.path H.closed₂
      (isLowRegular_of_isRegularPath H.snd G₂)
  · rw [(H.hasFlavour hc).levelMap_comp hf]
    refine congrArg (levelMap · f.levels) (funext₃ fun x v n => ?_)
    exact (FloerTheory.TriangleEdges.convolve_subtype (G := G₃) (a := fun x v => c x θ v)
      (b := strips m S) x.1 v.1 (fun v' hv' => Or.inr fun k =>
        (respectsBlock_strips m S fun φ => H.closed₃ _ _ ⟨φ⟩).eq_zero_of_notMem k hv' v.2) n).symm

/-- **Two triangle maps are homotopic** when the path at the top vertex is regular. -/
theorem IsTriangleMap.homotopic (H : IsTriangleCorner Δ p m f J G₁ G₂ G₃ θ hij hjl hil)
    (hp : 2 < p) (hp' : p ≠ ⊤) {P : D.PathOn} (hP : Δ.IsRegularPath p i l hil P)
    {φ φ' : (G₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2)}
    (hφ : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ) (hφ' : IsTriangleMap Δ p m f J G₁ G₂ G₃ θ P φ')
    (ha : HasFlavour f (restrictCoeff (discs m (J i j)) G₁ G₁))
    (hb : HasFlavour f (restrictCoeff (discs m P) G₃ G₃)) :
    ∃ h : (G₁ × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (G₃ × f.levels →₀ ZMod 2),
      h ∘ₗ lowerLevel (ZMod 2) G₁ f.levels = lowerLevel (ZMod 2) G₃ f.levels ∘ₗ h ∧
        φ - φ' = levelDifferential (restrictCoeff (discs m P) G₃ G₃) f.levels ∘ₗ h +
          h ∘ₗ levelDifferential (restrictCoeff (discs m (J i j)) G₁ G₁) f.levels := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  obtain ⟨c, hc, rfl⟩ := hφ
  obtain ⟨c', hc', rfl⟩ := hφ'
  have h := hc.areHomotopicCoefficients hc' hp hp' H.one hij hjl hil
    (by rw [withTop_left J P hjl]; exact H.fst) (by rw [withTop_right J P hij]; exact H.snd)
    (by rwa [withTop_self]) H.antichain₁ H.closed₁ H.antichain₂ H.closed₂ H.antichain₃ H.closed₃
    H.triangles (f := f) H.mem (by rw [withTop_right J P hij]; exact H.cycle)
    fun hm => H.finite hm (-1)
  rw [withTop_left J P hjl, withTop_self] at h
  exact h.exists_sub_eq (H.hasFlavour hc') ha hb

end FurtherProofs.FloerNaturality
