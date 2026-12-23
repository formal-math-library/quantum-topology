/-
Exchanges of circles for torsion pairs of an admissible multi-diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.DualCircles
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeSetting
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.TorsionSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionRectangles

/-!
# Exchanges between torsion pairs

Let lower families of circles of an admissible multi-diagram be given with upper families of two
handlebodies that make a connected sum of copies of `S¹ × S²`.  Every relation between a lower
family and upper ones of both handlebodies is to be rationally a sum of relations between two of
them.  This is so for a two-handle that changes the first Betti number.  Then the triangle maps of
the exchange on torsion generators commute up to homotopy with all changes of the lower circles and
of the upper circles of either handlebody.

## Main definitions

* `FurtherProofs.FloerNaturality.IsTorsionExchange`: the families.

## Main results

* `FurtherProofs.FloerNaturality.IsTorsionExchange.product`: the antichains of domains.
* `FurtherProofs.FloerNaturality.IsTorsionExchange.comp_first`,
  `FurtherProofs.FloerNaturality.IsTorsionExchange.comp_second`,
  `FurtherProofs.FloerNaturality.IsTorsionExchange.comp_lower`: exchanges and changes of circles.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {f : Flavour} {T T' T'' : Set (Fin N)}
  {i i' j j' l l' : Fin N}

/-- The families in `T` are lower circles of an admissible multi-diagram, those in `T'` and in `T''`
upper circles of two handlebodies.  The relations between three families, one of each set, come
rationally from two of them. -/
structure IsTorsionExchange (D : MultiDiagram N) (m : Fin D.k) (T T' T'' : Set (Fin N)) : Prop where
  /-- There is one basepoint. -/
  one : D.k = 1
  /-- The multi-diagram is admissible. -/
  admissible : D.IsAdmissible
  /-- Lower families are no upper ones of the first handlebody. -/
  ne_first : ∀ a ∈ T, ∀ b ∈ T', a ≠ b
  /-- Lower families are no upper ones of the second handlebody. -/
  ne_second : ∀ a ∈ T, ∀ b ∈ T'', a ≠ b
  /-- The two handlebodies have different families. -/
  ne : ∀ b ∈ T', ∀ b' ∈ T'', b ≠ b'
  /-- The lower families are related. -/
  lower : ∀ a ∈ T, ∀ b ∈ T, AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)
  /-- The upper families of the first handlebody are related. -/
  first : ∀ a ∈ T', ∀ b ∈ T', AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)
  /-- The upper families of the second handlebody are related. -/
  second : ∀ a ∈ T'', ∀ b ∈ T'', AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b)
  /-- The relations between three families. -/
  relations : ∀ a ∈ T, ∀ b ∈ T', ∀ b' ∈ T'', HaveFamilyRelations one m a b b'

/-- Related families span the same rational classes. -/
theorem familySpan_le_of_areEquivalentFamilies (hk : D.k = 1)
    (h : AreEquivalentFamilies (D.w m) (D.curve i) (D.curve j)) :
    InvolutiveCobordism.familySpan hk m i ≤ InvolutiveCobordism.familySpan hk m j := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  have hi := isAttachingFamily_curve hk m i
  have hj := isAttachingFamily_curve hk m j
  obtain ⟨p, hp⟩ := (mem_windingSpan_iff_exists_sum hj.1).1
    ((FloerTheory.TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h).le
      (degree_mem_windingSpan (γ := circleMap (hi.1 k)) (hi.1 k).isEmbedding ⟨k, rfl⟩))
  have e : circleClass ℚ (circleMap (hi.1 k)) =
      ∑ c, (p c : ℚ) • circleClass ℚ (circleMap (hj.1 c)) := LinearMap.ext fun u => by
    simp [← hp, LinearMap.sum_apply]
  exact mem_of_eq_of_mem e (sum_mem_systemSpan hj p)

namespace IsTorsionExchange

variable (H : IsTorsionExchange D m T T' T'')
include H

/-- The lower circles and the upper ones of the first handlebody. -/
theorem fst (f : Flavour) : IsSideSetting D m f T T' (torsionGenerators D m) :=
  isSideSetting_torsionGenerators H.one H.admissible H.ne_first H.lower H.first

/-- The lower circles and the upper ones of the second handlebody. -/
theorem snd (f : Flavour) : IsSideSetting D m f T T'' (torsionGenerators D m) :=
  isSideSetting_torsionGenerators H.one H.admissible H.ne_second H.lower H.second

/-- The upper circles of the two handlebodies. -/
theorem turn : IsSideSetting D m .minus T' T'' (torsionGenerators D m) :=
  isSideSetting_torsionGenerators H.one H.admissible H.ne H.first H.second

/-- **The antichains of an exchange.** -/
theorem product (f : Flavour) (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') :
    IsProductSetting D m f .minus f (torsionGenerators D m i j) (torsionGenerators D m j l)
      (torsionGenerators D m i l) :=
  isProductSetting_of_pairRelations H.one m (H.ne_first i hi j hj) (H.ne j hj l hl)
    (H.ne_second i hi l hl) (H.relations i hi j hj l hl) H.admissible
    (isClassClosed_torsionGenerators m _) (isClassClosed_torsionGenerators m _)
    (isClassClosed_torsionGenerators m _) subset_rfl subset_rfl subset_rfl f .minus f

section Composition

variable {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] (htop : HaveTops Δ m T' T'')
  {P P' R R' : D.PathOn}
include htop

/-- **Exchanges after changes of the first upper circles.** -/
theorem comp_first (hi : i ∈ T) (hj : j ∈ T') (hj' : j' ∈ T') (hl : l ∈ T'') {hij : i ≠ j}
    {hij' : i ≠ j'} {hil : i ≠ l} {hjj' : j ≠ j'} {hj'l : j' ≠ l} {hjl : j ≠ l}
    (hP : Δ.IsRegularPath 3 i j hij P) (hP' : Δ.IsRegularPath 3 i j' hij' P')
    (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i j' × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m i j' × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ'' : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjj' P P' φ) (hφ' : IsUpperMap Δ m f hj'l P' R φ')
    (hφ'' : IsUpperMap Δ m f hjl P R φ'') : AreHomotopicAt m P R (φ' ∘ₗ φ) φ'' := by
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hj'l
  obtain ⟨θ, hθ⟩ := htop j' hj' l hl hj'l Q hQ
  obtain ⟨Q', hQ'⟩ := exists_regularPath Δ hjl
  obtain ⟨θ', hθ', -⟩ := htop j hj l hl hjl Q' hQ'
  have H₃ := H.turn.product_lower Δ hj hj' hl hjj'
  have htors := fun y hy z hz q ψ => (H.turn.mem_lower j hj j' hj' l hl hjj' y hy z q ψ).1 hz
  have hmem := fun x hx p (v : D.Generator i l) (_ : v ∈ torsionGenerators D m i l) y hy z
    (_ : z ∈ torsionGenerators D m j' l) ψ (_ : Nonempty (D.TriClass p z v)) =>
      ((H.fst f).mem_upper i hi j hj j' hj' hjj' y hy x p ψ).1 hx
  have e := familySpan_le_of_areEquivalentFamilies H.one (H.first j hj j' hj')
  have e' := familySpan_le_of_areEquivalentFamilies H.one (H.first j' hj' j hj)
  exact comp_upper_of_homotopic ((H.fst f).product_upper Δ hi hj hj' hjj') (H.product f hi hj' hl)
    H₃ (H.product f hi hj hl) htors hmem (fun hJ ht hu => areHomotopicCoefficients_right_of_torsion
      hJ H.one H.admissible (.of_middle (le_sup_of_le_right (le_inf le_rfl e)))
      (H.relations i hi j' hj' l hl) (.of_middle (le_sup_of_le_left (le_inf e' le_rfl)))
      (H.relations i hi j hj l hl) htors hmem ht hu)
    (((H.turn.halfLower hl).hasTopProduct_lower hj hj' hjj' hj'l hjl hθ' hQ hθ).hasTopImage H₃
      htors) hP hP' hR hφ hφ' hφ''

/-- **Exchanges before changes of the second upper circles.** -/
theorem comp_second (hi : i ∈ T) (hj : j ∈ T') (hl : l ∈ T'') (hl' : l' ∈ T'') {hij : i ≠ j}
    {hil : i ≠ l} {hil' : i ≠ l'} {hll' : l ≠ l'} {hjl : j ≠ l} {hjl' : j ≠ l'}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    (hR' : Δ.IsRegularPath 3 i l' hil' R')
    {φ : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m i l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l' × f.levels →₀ ZMod 2)}
    {φ'' : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l' × f.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m f hjl P R φ) (hφ' : IsUpperMap Δ m f hll' R R' φ')
    (hφ'' : IsUpperMap Δ m f hjl' P R' φ'') : AreHomotopicAt m P R' (φ' ∘ₗ φ) φ'' := by
  obtain ⟨Q, hQ⟩ := exists_regularPath Δ hjl
  obtain ⟨θ, hθ⟩ := htop j hj l hl hjl Q hQ
  obtain ⟨Q', hQ'⟩ := exists_regularPath Δ hjl'
  obtain ⟨θ', hθ', -⟩ := htop j hj l' hl' hjl' Q' hQ'
  have H₃ := H.turn.product_upper Δ hj hl hl' hll'
  have htors := fun y hy z hz q ψ => (H.turn.mem_upper j hj l hl l' hl' hll' z hz y q ψ).1 hy
  have hmem := fun x (_ : x ∈ torsionGenerators D m i j) p v hv y
    (_ : y ∈ torsionGenerators D m j l) z hz (_ : Nonempty (D.TriClass x y p)) ψ =>
      ((H.snd f).mem_upper i hi l hl l' hl' hll' z hz p v ψ).2 hv
  have e := familySpan_le_of_areEquivalentFamilies H.one (H.second l hl l' hl')
  exact comp_upper_of_homotopic (H.product f hi hj hl) ((H.snd f).product_upper Δ hi hl hl' hll') H₃
    (H.product f hi hj hl') htors hmem (fun hJ ht hu => areHomotopicCoefficients_right_of_torsion
      hJ H.one H.admissible (H.relations i hi j hj l hl)
      (.of_middle (le_sup_of_le_right (le_inf le_rfl e)))
      (.of_middle (le_sup_of_le_right (le_inf le_rfl e))) (H.relations i hi j hj l' hl') htors hmem
      ht hu)
    (((H.turn.halfUpper hj).hasTopProduct_upper hl hl' hjl hll' hjl' hθ' hQ hθ).hasTopImage H₃
      htors) hP hR hR' hφ hφ' hφ''

/-- **Exchanges commute with changes of the lower circles.** -/
theorem comp_lower (hi : i ∈ T) (hi' : i' ∈ T) (hj : j ∈ T') (hl : l ∈ T'') {hii' : i ≠ i'}
    {hij : i ≠ j} {hil : i ≠ l} {hi'j : i' ≠ j} {hi'l : i' ≠ l} {hjl : j ≠ l}
    (hP : Δ.IsRegularPath 3 i' j hi'j P) (hP' : Δ.IsRegularPath 3 i j hij P')
    (hR : Δ.IsRegularPath 3 i' l hi'l R) (hR' : Δ.IsRegularPath 3 i l hil R')
    {φ : (torsionGenerators D m i' j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i j × f.levels →₀ ZMod 2)}
    {φ' : (torsionGenerators D m i' l × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    {ψ : (torsionGenerators D m i' j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i' l × f.levels →₀ ZMod 2)}
    {ψ' : (torsionGenerators D m i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (torsionGenerators D m i l × f.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m f hii' P P' φ) (hφ' : IsLowerMap Δ m f hii' R R' φ')
    (hψ : IsUpperMap Δ m f hjl P R ψ) (hψ' : IsUpperMap Δ m f hjl P' R' ψ') :
    AreHomotopicAt m P R' (ψ' ∘ₗ φ) (φ' ∘ₗ ψ) := by
  have hmem := fun y hy p v (_ : v ∈ torsionGenerators D m i l) x hx z
    (_ : z ∈ torsionGenerators D m j l) ψ (_ : Nonempty (D.TriClass p z v)) =>
      ((H.fst f).mem_lower i hi i' hi' j hj hii' x hx y p ψ).1 hy
  have hmem' := fun y (_ : y ∈ torsionGenerators D m i' j) p v hv x hx z
    (_ : z ∈ torsionGenerators D m j l) (_ : Nonempty (D.TriClass y z p)) ψ =>
      ((H.snd f).mem_lower i hi i' hi' l hl hii' x hx p v ψ).2 hv
  have e := familySpan_le_of_areEquivalentFamilies H.one (H.lower i' hi' i hi)
  exact comp_comm_of_homotopic ((H.fst f).product_lower Δ hi hi' hj hii') (H.product f hi hj hl)
    (H.product f hi' hj hl) ((H.snd f).product_lower Δ hi hi' hl hii')
    (fun hJ ht hu => areHomotopicCoefficients_outer_of_torsion hJ H.one H.admissible
      (.of_middle (le_sup_of_le_left (le_inf e le_rfl))) (H.relations i hi j hj l hl)
      (H.relations i' hi' j hj l hl) (.of_middle (le_sup_of_le_left (le_inf e le_rfl))) hmem hmem'
      ht hu) hmem hmem' (fun hQ => (H.fst f).lower.exists_isTopGenerator H.one hii' hi hi' hQ)
    (fun hQ => htop j hj l hl hjl _ hQ) hP hP' hR hR' hφ hφ' hψ hψ'

end Composition

end IsTorsionExchange

end FurtherProofs.FloerNaturality
