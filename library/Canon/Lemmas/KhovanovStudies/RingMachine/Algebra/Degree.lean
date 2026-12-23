/-
The lasagna machine over a commutative ring: degree (gradings and the lasagna algebra).
-/
import Canon.Lemmas.FloerLinks.Algebra.Degree
import Canon.Lemmas.KhovanovStudies.RingMachine.Algebra.Grading
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Ball.Product
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.Standard
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Reading.Natural

/-!
# Over a commutative ring: degree

The statements of
`Canon.Lemmas.FloerLinks.Algebra.Degree`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `Grading.AddsDegrees`: a product for balls adds the degrees and its empty class has degree zero.
* `Grading.fold_mem_part`: the composite along a schedule moves the degree by `σ χ` of its
  surface.
* `Grading.fold_one_mem_part`: a run on the class of the empty link lands in the sum of the
  degrees moved by `σ χ`.
* `Grading.exists_sphereValue_mem_part`: **The value in the sphere moves the degree by `σ χ` of
  the cut surface.**
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff
open Metric Lasagna Lasagna.GlTwo

noncomputable section

open FloerLinks

namespace KhovanovStudies.RingMachine.Grading

open FloerLinks.Grading

variable {k : Type} [CommRing k] {A : SpaceTheory k} {σ : ℤ} (G : Grading A σ)

/-- A product for balls adds the degrees and its empty class has degree zero. -/
def AddsDegrees (Bp : BallProduct A) : Prop :=
  (∀ L hL, Bp.one L hL ∈ G.part L 0 0) ∧
    ∀ {L K : SpaceLink} {o : R3} {ρ : ℝ} (hs : IsBallSplit L K o ρ) {a b c : ℤ} (hc : a + b = c)
      (i j : ℤ) (x : A.space L a) (y : A.space K b),
      x ∈ G.part L a i → y ∈ G.part K b j → Bp.mul hs hc x y ∈ G.part (L.insert K hs) c (i + j)

section Fold

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι : Type} [DecidableEq ι]
  (X : CappedSystem P ι) {p : P} {a : ι → ℝ}

theorem slab_part {L M : SpaceLink} {J : Finset ι} {s t : ℝ} (hst : s ≤ t)
    (hs : X.IsLevel J (p, s)) (ht : X.IsLevel J (p, t))
    (hL : (X.family J).IsLevelLink (CappedSystem.slabPath p s t 0) L)
    (hM : (X.family J).IsLevelLink (CappedSystem.slabPath p s t 1) M) (n q : ℤ) :
    (∃ N, IsHomologyFinite ((X.family J).between p s t) N) ∧
      (G.part L n q).map (A.pathMap (X.isTransversal_slabPath hst hs ht) hL hM n) ≤
        G.part M n (q + σ * eulerCharacteristic ((X.family J).between p s t)) := by
  obtain ⟨S, hS⟩ :=
    LevelFamily.exists_pathCobordism (X.isTransversal_slabPath hst hs ht) hL hM
  obtain ⟨hN, he⟩ := LevelFamily.eulerCharacteristic_slab hst hs.isRegular ht.isRegular
    (fun _ hx => X.mem_dom_of_between hs.mem ht.mem hx.1 hx.2)
    (show (X.family J).IsPathCobordism (fun u => (p, s + restProfile u * (t - s))) S by
      rwa [CappedSystem.slabPath_eq] at hS)
  refine ⟨hN, he ▸ ?_⟩
  rw [A.pathMap_eq _ hL hM hS]
  exact G.map_part' S n q

theorem relabel_part {L M : SpaceLink} {J : Finset ι} {s : ℝ}
    (hr : (X.family J).IsRegular (p, s)) (hL : (X.family J).IsLevelLink (p, s) L)
    (hM : (X.family J).IsLevelLink (p, s) M) (n q : ℤ) :
    (G.part L n q).map (A.relabel hr hL hM n) ≤ G.part M n q := by
  obtain ⟨S, hS⟩ := LevelFamily.exists_pathCobordism hr.isTransversal_const hL hM
  have he : S.surface = (X.family J).timeSlab p fun _ => s := by
    rw [Knot.LinkCobordism.surface, hS.1]
    rfl
  obtain ⟨-, -, h0⟩ := LevelFamily.exists_isHomologyFinite_timeSlab hr
  rw [SpaceTheory.relabel, A.pathMap_eq _ hL hM hS]
  refine (G.map_part' S n q).trans_eq ?_
  rw [he, h0, mul_zero, add_zero]

variable [FiniteDimensional ℝ P] {Bp : BallProduct A} (hBp : G.AddsDegrees Bp)
  (ha : ∀ i, (p, a i) ∈ (X.sect i).dom) {d : ι → ℤ} (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

include hBp in
/-- The composite along a schedule moves the degree by `σ χ` of its surface. -/
theorem fold_mem_part (j : ι → ℤ) (hv : ∀ i, v i ∈ G.part _ _ (j i)) :
    ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ} (hs : X.IsSchedule p a J t l τ) {n m : ℤ}
      (e : n + (l.map d).sum = m) {q : ℤ} {x : A.space (X.link hs.start) n},
      x ∈ G.part (X.link hs.start) n q →
      (∃ N, IsHomologyFinite (X.foldSurface p a J t l τ) N) ∧
        CappedSystem.fold X Bp ha v J t l τ hs e x ∈ G.part (X.link hs.finish) m
          (q + (l.map j).sum + σ * eulerCharacteristic (X.foldSurface p a J t l τ))
  | J, t, [], τ, hs, n, m, e, q, x, hx => by
    refine ⟨X.exists_isHomologyFinite_foldSurface_nil hs, ?_⟩
    obtain ⟨hJ, hle, ht, hτ⟩ := id hs
    subst hJ
    obtain rfl : n = m := by simpa using e
    simp only [CappedSystem.fold, LinearMap.comp_apply, SpaceTheory.castDeg_rfl,
      List.map_nil, List.sum_nil, add_zero]
    exact (G.slab_part X hle ht hτ (by rw [CappedSystem.slabPath_zero]; exact X.isLevelLink_link ht)
      (by rw [CappedSystem.slabPath_one]; exact X.isLevelLink_link hτ) n q).2 ⟨x, hx, rfl⟩
  | J, t, i :: l, τ, hs, n, m, e, q, x, hx => by
    obtain ⟨⟨N, hN⟩, h1⟩ := G.slab_part X hs.2.1 hs.2.2.1 hs.2.2.2.1
      (by rw [CappedSystem.slabPath_zero]; exact X.isLevelLink_link hs.2.2.1)
      (by rw [CappedSystem.slabPath_one]; exact X.isLevelLink_link hs.2.2.2.1) n q
    have h2 := hBp.2 (X.isBallSplit hs.1 hs.2.2.2.1 hs.2.2.2.2.1)
      (rfl : n + d i = n + d i) _ _ _ (v i) (h1 ⟨x, hx, rfl⟩) (hv i)
    have h3 := G.relabel_part X (hs.2.2.2.1.erase hs.1 hs.2.2.2.2.1).isRegular
      (X.isLevelLink_insert hs.1 hs.2.2.2.1 hs.2.2.2.2.1)
      (X.isLevelLink_link (hs.2.2.2.1.erase hs.1 hs.2.2.2.2.1)) (n + d i) _ ⟨_, h2, rfl⟩
    obtain ⟨hN', h4⟩ := fold_mem_part j hv hs.2.2.2.2.2 (n := n + d i) (m := m)
      (by simpa [add_assoc] using e) h3
    obtain ⟨hN'', hχ⟩ := X.exists_isHomologyFinite_foldSurface_cons hs hN hN'
    refine ⟨hN'', ?_⟩
    convert h4 using 2
    · rw [hχ, List.map_cons, List.sum_cons]
      ring
    · simp [CappedSystem.fold, CappedSystem.ins]
      rfl

end Fold

section Value

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type}
  [DecidableEq ι] [Fintype ι] {Bp : BallProduct A} (hBp : G.AddsDegrees Bp)

include hBp

/-- A run on the class of the empty link lands in the sum of the degrees moved by `σ χ`. -/
theorem fold_one_mem_part (X : ConedSurface P ι) {p : P} {a : ι → ℝ}
    (ha : ∀ i, (p, a i) ∈ (X.toCapped.sect i).dom) {d j : ι → ℤ}
    (v : ∀ i, A.space (X.toCapped.sectLink (ha i)) (d i)) (hv : ∀ i, v i ∈ G.part _ _ (j i))
    {t τ : ℝ} {l : List ι} (hs : X.toCapped.IsSchedule p a Finset.univ t l τ)
    (he : ∀ s ≤ t, ∀ x, ((p, s), x) ∉ (X.toCapped.family Finset.univ).carrier)
    (h0 : (X.toCapped.link hs.start).1 = 0) {m : ℤ} (e : 0 + (l.map d).sum = m) :
    CappedSystem.fold X.toCapped Bp ha v Finset.univ t l τ hs e (Bp.one _ h0) ∈
      G.part (X.toCapped.link hs.finish) m
        ((∑ i, j i) + σ * eulerCharacteristic (X.cutSurface p a τ)) := by
  obtain ⟨-, h⟩ := G.fold_mem_part X.toCapped hBp ha v j hv hs e (hBp.1 _ h0)
  have hset : X.toCapped.foldSurface p a Finset.univ t l τ = X.cutSurface p a τ := by
    ext z
    rw [X.mem_foldSurface_iff hs]
    refine ⟨fun h => ⟨h.1, h.2.1.2, fun i hi => absurd (h.2.2 i (Finset.mem_univ i) hi.1)
      (not_le.2 hi.2)⟩, fun h => ⟨h.1, ⟨?_, h.2.1⟩, fun i _ hd => not_lt.1 fun hlt =>
        h.2.2 i ⟨hd, hlt⟩⟩⟩
    exact not_lt.1 fun hlt => he z.2 hlt.le z.1 ⟨h.1, fun i hi => not_lt.1 fun hd =>
      h.2.2 i ⟨hd, hlt.trans_le (hs.le_height i ((hs.mem_iff i).2 hi))⟩⟩
  rwa [zero_add, hset, hs.sum_eq] at h

variable {τ : ℝ} {K : ι → RoundLink} {R : RoundLink}

/-- **The value in the sphere moves the degree by `σ χ` of the cut surface.** -/
theorem exists_sphereValue_mem_part {X : ConedSurface P ι} (E : X.toCapped.SphereEnds τ K R)
    (p : P) {r : ι → ℕ} (hr : Function.Injective r) {d : ι → ℤ} {m : ℤ} (e : ∑ i, d i = m) :
    ∃ a : ι → ℝ, (∀ i, (X.centre i p).2 < a i) ∧
      ∀ (j : ι → ℤ) (v : ∀ i, (sphereTheory A).space (K i) (d i)),
        (∀ i, v i ∈ G.spherePart (K i) (d i) (j i)) →
        CappedSystem.SphereEnds.sphereValue E (sphereTheory A) Bp p r e v ∈
          G.spherePart R m ((∑ i, j i) + σ * eulerCharacteristic (X.cutSurface p a τ)) := by
  obtain ⟨a, t, l, ha, h⟩ := X.toCapped.exists_run (E.isLevel' p)
  refine ⟨a, fun i => (ha i).1, fun j v hv => ?_⟩
  rw [CappedSystem.SphereEnds.sphereValue_eq E (sphereTheory A) Bp hr e ha v,
    CappedSystem.value_eq X.toCapped Bp ha (E.isLevel' p) hr e ha h]
  have top : ∀ {n q : ℤ} {x : A.space (X.toCapped.link (E.isLevel' p)) n},
      x ∈ G.part (X.toCapped.link (E.isLevel' p)) n q →
        CappedSystem.SphereEnds.topClass E (sphereTheory A) p n x ∈ G.spherePart R n q := by
    intro n q x hx
    rw [← G.spherePart_chart] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [← G.spherePart_transport (E.output p) (E.output_preserves' p)
      (X.toCapped.link (E.isLevel' p)).round R
      (E.output_image' p _ (X.toCapped.isLevelLink_link (E.isLevel' p))) n q]
    exact ⟨y, hy, by simp [CappedSystem.SphereEnds.topClass]⟩
  refine top (Submodule.smul_mem _ _ ?_)
  refine G.fold_one_mem_part hBp X ha _ (fun i => ?_) h.1 h.2 h.link_fst_eq_zero _
  rw [CappedSystem.SphereEnds.sectMove_sectClass E (sphereTheory A)]
  have hx := hv i
  rw [← G.spherePart_transport (E.input i (p, a i)) (E.input_preserves' i _ (ha i))
    (X.toCapped.sectLink (ha i)).round (K i)
    (E.input_image' i _ (ha i) _ (X.toCapped.isLevelLink_sectLink (ha i))) (d i) (j i)] at hx
  obtain ⟨y, hy, e'⟩ := hx
  rw [← G.spherePart_chart (X.toCapped.sectLink (ha i)) (d i) (j i), ← e']
  exact ⟨y, hy, by simp [CappedSystem.SphereEnds.sectClass]⟩

end Value

variable {Bp : BallProduct A} (hBp : G.AddsDegrees Bp) {ι : Type} [Fintype ι] [LinearOrder ι]
  {L : ι → SphereLink} {T : SphereLink}

include hBp in
/-- **The standard value moves the degree by `σ χ` of the surface.** -/
theorem standardValue_mem_part (D : Lasagna.Diagram L T) {d j : ι → ℤ} {m : ℤ}
    (e : ∑ i, d i = m) (v : ∀ i, (sphereTheory A).space (mirrorRound (L i)) (d i))
    (hv : ∀ i, v i ∈ G.spherePart (mirrorRound (L i)) (d i) (j i)) :
    standardValue D (sphereTheory A) Bp e v ∈ G.spherePart (mirrorRound T) m
      ((∑ i, j i) + σ * eulerCharacteristic D.surface.carrier) := by
  set F := standardFrame D (γ := fun _ : ℝ => standardPoint (T := T)) contMDiff_const
  have hp : F.view.output 0 Pole.pole ∉ T.carrier :=
    pole_standardFrame_notMem D standardPoint_notMem
  obtain ⟨X⟩ := exists_coneSetup (F.still 0) (F.fitTwist 0)
  obtain ⟨a, ha, h⟩ := G.exists_sphereValue_mem_part hBp
    (X.toReading (fun i u => F.fits_fitTwist 0 i u) (fun _ => hp)).ends (0 : ℝ) orderRank_injective
    e
  have h' := h j v hv
  rw [X.eulerCharacteristic_cutSurface (fun i u => F.fits_fitTwist 0 i u) (fun _ => hp) (a := a)
    ha zero_le_one] at h'
  have e₁ := BallFrame.sphereValue_toReading (sphereTheory A) Bp e X
    (fun i u => F.fits_fitTwist 0 i u) (fun _ => hp) 0
  rw [BallFrame.frameValue_comap (sphereTheory A) Bp e contDiff_const (0 : ℝ) hp]
    at e₁
  change BallFrame.frameValue (F := F) (sphereTheory A) Bp e 0 hp v ∈ _
  rw [← e₁]
  exact h'

end KhovanovStudies.RingMachine.Grading

end
