/-
Lemmas only: lower families of circles with upper ones of two handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeComposition
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.GuardedTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.OneTorsionClass

/-!
# Upper families of two handlebodies

Let lower families of circles be given with upper families of two handlebodies that make a connected
sum of copies of `S¹ × S²`.  Then a change from the first upper circles to the second ones, an
*exchange*, has triangle maps with a top generator in the corner.  Up to homotopy they commute with
all changes of the lower circles and of the upper circles of either handlebody.

## Main definitions

* `FurtherProofs.FloerNaturality.IsExchangeSetting`: the families and their generators.
* `FurtherProofs.FloerNaturality.HaveTops`: top generators of two sets of families.

## Main results

* `FurtherProofs.FloerNaturality.IsExchangeSetting.product`: the antichains of domains.
* `FurtherProofs.FloerNaturality.IsExchangeSetting.comp_first`,
  `FurtherProofs.FloerNaturality.IsExchangeSetting.comp_second`,
  `FurtherProofs.FloerNaturality.IsExchangeSetting.comp_lower`: exchanges and changes of circles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' T'' : Set (Fin N)}
  {S : ∀ a b : Fin N, Set (D.Generator a b)} {i i' j j' l l' : Fin N}

/-- The families in `T` are lower circles, and those in `T'` and in `T''` are upper circles of two
handlebodies that make a connected sum of copies of `S¹ × S²`.  Windings along the first upper
circles that come from the others are windings along the second ones. -/
structure IsExchangeSetting (D : MultiDiagram N) (m : Fin D.k) (f : Flavour)
    (T T' T'' : Set (Fin N)) (S : ∀ a b : Fin N, Set (D.Generator a b)) : Prop where
  /-- The lower circles and the first upper ones. -/
  fst : IsSideSetting D m f T T' S
  /-- The lower circles and the second upper ones. -/
  snd : IsSideSetting D m f T T'' S
  /-- The two sets of upper circles. -/
  turn : IsSideSetting D m .minus T' T'' (torsionGenerators D m)
  /-- The windings along the first upper circles. -/
  span : ∀ a ∈ T, ∀ b ∈ T', ∀ b' ∈ T'',
    familySpan D b ⊓ (familySpan D a ⊔ familySpan D b') ≤ familySpan D b'
  /-- The windings along the upper circles. -/
  pure : ∀ b ∈ T', ∀ b' ∈ T'', IsPureIn (familySpan D b ⊔ familySpan D b')
  /-- There are guards with the value at the basepoint prescribed. -/
  guard : ∀ a ∈ T, ∀ b' ∈ T'',
    HasDomainGuard D (blockDomains D T ⊔ blockDomains D (T' ∪ T'')) (range D.w) (S a b')
  /-- For a flavour with negative levels there are guards without it. -/
  strong : (-1 : ℤ) ∈ f.levels → ∀ a ∈ T, ∀ b' ∈ T'',
    HasDomainGuard D (blockDomains D T ⊔ blockDomains D (T' ∪ T'')) ∅ (S a b')

/-- Pairs of a family in `T` and one in `T'` have top generators. -/
def HaveTops (Δ : MultiAnalyticData D) [Fact (1 ≤ (3 : ℝ≥0∞))] (m : Fin D.k) (T T' : Set (Fin N)) :
    Prop :=
  ∀ b ∈ T, ∀ b' ∈ T', ∀ (h : b ≠ b') (Q : D.PathOn), Δ.IsRegularPath 3 b b' h Q →
    ∃ θ, IsTopGenerator (range ∘ D.curve b) (range ∘ D.curve b') (D.w m) Q θ

/-- Periodic domains of two families. -/
theorem blockDomains_pair_le {a b : Fin N} (ha : a ∈ T) (hb : b ∈ T) :
    blockDomains D {a, b} ≤ blockDomains D T :=
  blockDomains_mono (pair_subset ha hb)

namespace IsExchangeSetting

variable (H : IsExchangeSetting D m f T T' T'' S)
include H

/-- The torsion generators of two upper families lie in one structure. -/
theorem hasOneTorsionClass (hj : j ∈ T') (hl : l ∈ T'') : HasOneTorsionClass D m j l :=
  hasOneTorsionClass_of_isPureIn H.fst.one m (H.turn.ne j hj l hl) (H.pure j hj l hl)

/-- **The antichains of an exchange.** -/
theorem product (Δ : MultiAnalyticData D) (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') :
    IsProductSetting D m f .minus f (S i j) (torsionGenerators D m j l) (S i l) := by
  have hij := H.fst.ne i hi j hj
  have hjl := H.turn.ne j hj l hl
  have hil := H.snd.ne i hi l hl
  exact isProductSetting_of_loops Δ H.fst.one hij hjl hil
    (isDiscSetting_of_hasDomainGuard hij (H.fst.closed i hi j hj hij) (H.fst.guard i hi j hj)
      fun hf => H.fst.strong hf i hi j hj)
    (isDiscSetting_of_hasDomainGuard hjl (H.turn.closed j hj l hl hjl) (H.turn.guard j hj l hl)
      fun hf => H.turn.strong hf j hj l hl) (H.snd.closed i hi l hl hil) (H.guard i hi l hl)
    (fun hf => H.strong hf i hi l hl) fun x _ y hy v _ =>
      hasCornerLoops_second H.fst.one m hij hjl hil
        ((blockDomains_pair_le (.inl hj) (.inr hl)).trans le_sup_right) hy (H.span i hi j hj l hl)

section Composition

variable {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] (htop : HaveTops Δ m T' T'')
  {P P' R R' : D.PathOn}
include htop

/-- **Exchanges after changes of the first upper circles.** -/
theorem comp_first (hi : i ∈ T) (hj : j ∈ T') (hj' : j' ∈ T') (hl : l ∈ T'') {hij : i ≠ j}
    {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'} {hj'l : j' ≠ l} {hjl : j ≠ l}
    (hP : Δ.IsRegularPath 3 i j hij P) (hP' : Δ.IsRegularPath 3 i j' hij' P')
    (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i j' × f.levels →₀ ZMod 2)}
    {φ' : (S i j' × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ'' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjj' P P' φ) (hφ' : IsUpperMap Δ m f hj'l P' R φ')
    (hφ'' : IsUpperMap Δ m f hjl P R φ'') : AreHomotopicAt m P R (φ' ∘ₗ φ) φ'' := by
  have hB : blockDomains D {j, j'} ⊔ blockDomains D {j', l} ≤
      blockDomains D T ⊔ blockDomains D (T' ∪ T'') :=
    (sup_le (blockDomains_pair_le (.inl hj) (.inl hj'))
      (blockDomains_pair_le (.inl hj') (.inr hl))).trans le_sup_right
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hj'l
  obtain ⟨θ, hθ⟩ := htop j' hj' l hl hj'l Q hQ
  have H₃ := H.turn.product_lower Δ hj hj' hl hjj'
  have htors := fun y hy z hz q ψ => (H.turn.mem_lower j hj j' hj' l hl hjj' y hy z q ψ).1 hz
  exact comp_upper_of_span (H.fst.product_upper Δ hi hj hj' hjj') (H.product Δ hi hj' hl) H₃
    (H.product Δ hi hj hl)
    (inf_le_left.trans (H.fst.upper.isBlock j hj j' hj').le) (H.span i hi j' hj' l hl)
    ((H.guard i hi l hl).mono hB subset_rfl subset_rfl)
    (fun hf => (H.strong hf i hi l hl).mono hB subset_rfl subset_rfl)
    htors (fun x hx p v _ y hy z _ ψ _ => (H.fst.mem_upper i hi j hj j' hj' hjj' y hy x p ψ).1 hx)
    (((H.turn.halfLower hl).hasTopProduct_lower hj hj' hjj' hj'l hjl (H.hasOneTorsionClass hj hl) hQ
      hθ).hasTopImage H₃ htors) hP hP' hR hφ hφ' hφ''

/-- **Exchanges before changes of the second upper circles.** -/
theorem comp_second (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') (hl' : l' ∈ T'') {hij : i ≠ j}
    {hil : i ≠ l} {hil' : i ≠ l'} {hll' : l ≠ l'} {hjl : j ≠ l} {hjl' : j ≠ l'}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hR' : Δ.IsRegularPath 3 i l' hil' R')
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {φ' : (S i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l' × f.levels →₀ ZMod 2)}
    {φ'' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l' × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hll' R R' φ')
    (hφ'' : IsUpperMap Δ m f hjl' P R' φ'') : AreHomotopicAt m P R' (φ' ∘ₗ φ) φ'' := by
  have hB : blockDomains D {j, l} ⊔ blockDomains D {l, l'} ≤
      blockDomains D T ⊔ blockDomains D (T' ∪ T'') :=
    (sup_le (blockDomains_pair_le (.inl hj) (.inr hl))
      (blockDomains_pair_le (.inr hl) (.inr hl'))).trans le_sup_right
  have hspan := H.snd.upper.isBlock l hl l' hl'
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨θ, hθ⟩ := htop j hj l hl hjl Q hQ
  have H₃ := H.turn.product_upper Δ hj hl hl' hll'
  have htors := fun y hy z hz q ψ => (H.turn.mem_upper j hj l hl l' hl' hll' z hz y q ψ).1 hy
  exact comp_upper_of_span (H.product Δ hi hj hl) (H.snd.product_upper Δ hi hl hl' hll') H₃
    (H.product Δ hi hj hl')
    ((inf_le_inf_left _ (sup_le le_sup_right (sup_le le_sup_left
      (hspan.ge.trans le_sup_right)))).trans (H.span i hi j hj l hl)) (inf_le_left.trans hspan.le)
    ((H.guard i hi l' hl').mono hB subset_rfl subset_rfl)
    (fun hf => (H.strong hf i hi l' hl').mono hB subset_rfl subset_rfl)
    htors (fun x _ p v hv y _ z hz _ ψ => (H.snd.mem_upper i hi l hl l' hl' hll' z hz p v ψ).2 hv)
    (((H.turn.halfUpper hj).hasTopProduct_upper hl hl' hjl hll' hjl' (H.hasOneTorsionClass hj hl')
      hQ hθ).hasTopImage H₃ htors) hP hR hR' hφ hφ' hφ''

/-- **Exchanges commute with changes of the lower circles.** -/
theorem comp_lower (hi : i ∈ T) (hi' : i' ∈ T) (hj : j ∈ T') (hl : l ∈ T'') {hii' : i ≠ i'}
    {hij : i ≠ j} {hil : i ≠ l} {hi'j : i' ≠ j} {hi'l : i' ≠ l} {hjl : j ≠ l}
    (hP : Δ.IsRegularPath 3 i' j hi'j P) (hP' : Δ.IsRegularPath 3 i j hij P')
    (hR : Δ.IsRegularPath 3 i' l hi'l R) (hR' : Δ.IsRegularPath 3 i l hil R')
    {φ : (S i' j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i j × f.levels →₀ ZMod 2)}
    {φ' : (S i' l × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    {ψ : (S i' j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i' l × f.levels →₀ ZMod 2)}
    {ψ' : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hii' P P' φ) (hφ' : IsLowerMap Δ m f hii' R R' φ')
    (hψ : IsUpperMap Δ m f hjl P R ψ) (hψ' : IsUpperMap Δ m f hjl P' R' ψ') :
    AreHomotopicAt m P R' (ψ' ∘ₗ φ) (φ' ∘ₗ ψ) := by
  have hB : blockDomains D {i, i'} ⊔ blockDomains D {j, l} ≤
      blockDomains D T ⊔ blockDomains D (T' ∪ T'') :=
    sup_le_sup (blockDomains_pair_le hi hi') (blockDomains_pair_le (.inl hj) (.inr hl))
  exact comp_comm_of_span (H.fst.product_lower Δ hi hi' hj hii') (H.product Δ hi hj hl)
    (H.product Δ hi' hj hl) (H.snd.product_lower Δ hi hi' hl hii')
    (inf_le_left.trans (H.fst.lower.isBlock i' hi' i hi).le) (H.span i hi j hj l hl)
    ((H.guard i hi l hl).mono hB subset_rfl subset_rfl)
    (fun hf => (H.strong hf i hi l hl).mono hB subset_rfl subset_rfl)
    (fun y hy p v _ x hx z _ ψ _ => (H.fst.mem_lower i hi i' hi' j hj hii' x hx y p ψ).1 hy)
    (fun y _ p v hv x hx z _ _ ψ => (H.snd.mem_lower i hi i' hi' l hl hii' x hx p v ψ).2 hv)
    (fun hQ => H.fst.lower.exists_isTopGenerator H.fst.one hii' hi hi' hQ)
    (fun hQ => htop j hj l hl hjl _ hQ) hP hP' hR hR' hφ hφ' hψ hψ'

end Composition

end IsExchangeSetting

end FurtherProofs.FloerNaturality
