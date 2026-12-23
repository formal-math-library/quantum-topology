/-
The signs of unions of four-manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UnionDegree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedOrientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LimitParities

/-!
# The union law of signs

Some outgoing ends of a four-manifold are joined to incoming ends of another one by longer and
longer necks.  Let the linearised equations over the two halves and over the whole manifolds be
oriented for all limits at the ends, coherently with the orientations over the cylinders.  Then the
orientation of the linearised equation at a glued connection is the product of those at the
connections on the halves, up to one sign for each neck and a sign which changes with the limits in
a known way.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isGlued`: **the union law of signs**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I₁ L] [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {ρ : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (ρ i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
  {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} 


variable [l.NeBot] [Fintype η] [Fintype κ] [Fintype κ']

section Signs

variable (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (hQ : ∀ i, (Q i).IsCylindrical (W i))
  (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
  (hN' : ∀ k, (N' k).term.IsRegular) (hm' : ∀ l x, ((Q'.metric l).toFun x).PosDef)
  (hm'' : ∀ l x, ((Q''.metric l).toFun x).PosDef)
  (hm : ∀ i l x, (((Q i).metric l).toFun x).PosDef) {o' : ∀ x, Q'.Signs (W'.withLimits x)}
  {o'' : ∀ x, Q''.Signs (W''.withLimits x)} {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
include hQ hK hN hN' hm' hm'' hm

/-- Signs which multiply for one parameter give orientations which are glued for all parameters. -/
private theorem exists_isGlued_of_multipliesAlong {χ : ι → ℤ}
    {σ' : BorderFunction F'.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T'.volume)}
    {σ'' : BorderFunction F''.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T''.volume)}
    {σ : ∀ i, BorderFunction (F i).imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (T i).volume)}
    (hσ' : W'.AreSigns o' 0 B σ') (hσ'' : W''.AreSigns o'' 0 B' σ'')
    (hσ : ∀ i, (W i).AreSigns (o i) 0 (outerLimits B B') (σ i))
    (hB : ∀ k, B (.inl k) = B' (.inl k))
    (hχ : MultipliesAlong l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.joinsEnds i).isIdentification_forms_left (h.joinsEnds i).isIdentification_forms_right) χ
      (fun i => (W i).limitClass (Q i) 0 (outerLimits B B')) σ (W'.limitClass Q' 0 B) σ'
      (W''.limitClass Q'' 0 B') σ'') (l₁ : Λ') (l₂ : Λ'') :
    ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂, Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
        (h.joinsEnds i).isIdentification_forms_left (h.joinsEnds i).isIdentification_forms_right)
      (fun i _ _ => χ i) (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B'))
      (W'.nearSigns o' U₁ B) (W''.nearSigns o'' U₂ B') := by
  obtain ⟨A', hA'⟩ := W'.exists_mem_constant B
  obtain ⟨A'', hA''⟩ := W''.exists_mem_constant B'
  have hA (i : ι) := (h.hasOuterEnds i).glue_mem_constant (h.joinsEnds i) hA' hA''
  obtain ⟨s', hs', t'⟩ := exists_orientsMoving h.isCylindrical_left (Sum.rec hK hN) hm' o'
    (isField_of_mem_constant hA') (constant_subset_near hA')
  obtain ⟨s'', hs'', t''⟩ := exists_orientsMoving h.isCylindrical_right (Sum.rec hK hN') hm'' o''
    (isField_of_mem_constant hA'') (constant_subset_near hA'')
  choose s hs t using fun i => exists_orientsMoving (hQ i) (Sum.rec hN hN') (hm i) (o i)
    (isField_of_mem_constant (hA i)) (constant_subset_near (hA i))
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hχ.exists_multipliesOver hs hs' hs''
    (fun z => h.isSplitting_glue hA' hA'' hB z) (z₀ := 0)
    (fun i => operator_mem_limitClass (hQ i) (isField_of_mem_constant (hA i))
      (constant_subset_near (hA i)))
    (operator_mem_limitClass h.isCylindrical_left (isField_of_mem_constant hA')
      (constant_subset_near hA'))
    (operator_mem_limitClass h.isCylindrical_right (isField_of_mem_constant hA'')
      (constant_subset_near hA''))
    (fun i _ _ S hS hi => (t i 0 (isField_of_mem_constant (hA i)) (constant_subset_near (hA i)) S hS
      hi).trans (hσ i (isField_of_mem_constant (hA i)) (constant_subset_near (hA i)) S hS hi).symm)
    (fun S hS hi => (t' 0 (isField_of_mem_constant hA') (constant_subset_near hA') S hS hi).trans
      (hσ' (isField_of_mem_constant hA') (constant_subset_near hA') S hS hi).symm)
    (fun S hS hi => (t'' 0 (isField_of_mem_constant hA'') (constant_subset_near hA'') S hS hi).trans
      (hσ'' (isField_of_mem_constant hA'') (constant_subset_near hA'') S hS hi).symm) l₁ l₂
  refine ⟨U₁, hU₁, U₂, hU₂, hU.isGlued hχ.isExhausting (f := fun _ z => z.1.1) (fun _ z => z.2.1)
    (g := fun z z' => (z.1.1, z'.1.1)) (fun z z' => ⟨z.2.1, z'.2.1⟩) (fun i z _ _ S hS hi => ?_)
      (fun z z' _ _ S hS hi => ?_) fun z z' _ _ S hS hi => ?_⟩
  · exact AreSigns.eq_sign_nearSigns (isField_of_mem_constant (hA i)) (constant_subset_near (hA i))
      (t i) z S hS hi
  · exact AreSigns.eq_sign_nearSigns (isField_of_mem_constant hA') (constant_subset_near hA') t' z
      S hS hi
  · exact AreSigns.eq_sign_nearSigns (isField_of_mem_constant hA'') (constant_subset_near hA'') t''
      z' S hS hi

variable [DecidableEq η] [DecidableEq κ] [DecidableEq κ']
  {a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2} (ha' : W'.HasParity Q' a')
  {a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2} (ha'' : W''.HasParity Q'' a'')
  {a : ι → (∀ k, (Sum.elim N N' k).CriticalClass) → ZMod 2}
  (ha : ∀ i, (W i).HasParity (Q i) (a i))
include h ha' ha'' ha

/-- The parities add up. -/
private theorem eventually_parity_eq (hB : ∀ k, B (.inl k) = B' (.inl k)) :
    ∀ᶠ i in l, (a i fun k => ⟦outerLimits B B' k⟧) =
      (a' fun k => ⟦B k⟧) + a'' fun k => ⟦B' k⟧ := by
  filter_upwards [(h.isGlueingAlong hQ hK hN hN' hm' hm'' hm hB 0).eventually_hasParity
    (hasParity_limitClass h.isCylindrical_left (Sum.rec hK hN) (hm' 0) ha' B)
    (hasParity_limitClass h.isCylindrical_right (Sum.rec hK hN') (hm'' 0) ha'' B')] with i hi
  exact (hasParity_limitClass (hQ i) (Sum.rec hN hN') (hm i 0) (ha i) _).unique hi
    ((hasEnds (Sum.rec hN hN') (hQ i) (hm i 0)).isOperatorClass _)

variable {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ} {r : κ ⊕ κ' → ℕ}
  {dK : ∀ k, (K k).CriticalClass → ZMod 2} {dN : ∀ k, (N k).CriticalClass → ZMod 2}
  {dN' : ∀ k, (N' k).CriticalClass → ZMod 2}
  (hdK : ∀ k, (K k).cylinder.HasParity ((K k).family Unit) fun x =>
    dK k (x (.inl 0)) + dK k (x (.inr 0)))
  (hdN : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
    dN k (x (.inl 0)) + dN k (x (.inr 0)))
  (hdN' : ∀ k, (N' k).cylinder.HasParity ((N' k).family Unit) fun x =>
    dN' k (x (.inl 0)) + dN' k (x (.inr 0)))
  {oK : ∀ k, (K k).Signs} {oN : ∀ k, (N k).Signs} {oN' : ∀ k, (N' k).Signs}
  (ho' : W'.IsCoherent r₁ (Sum.rec dK dN) (Sum.rec oK oN) Q' o')
  (ho'' : W''.IsCoherent r₂ (Sum.rec dK dN') (Sum.rec oK oN') Q'' o'')
  (ho : ∀ i, (W i).IsCoherent r (Sum.rec dN dN') (Sum.rec oN oN') (Q i) (o i))
  {q : (∀ k, (K k).CriticalClass) → (∀ k, (N k).CriticalClass) →
    (∀ k, (N' k).CriticalClass) → ZMod 2}
  (hq : IsUnionDegree ε ε' r₁ r₂ r dK dN dN' a' a'' q)
include hdK hdN hdN' ho' ho'' ho hq

/-- The signs multiply for one parameter. -/
private theorem exists_multipliesAlong
    {σ' : (∀ k, {B // (Sum.elim K N k).term.IsCritical B}) →
      BorderFunction F'.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T'.volume)}
    {σ'' : (∀ k, {B // (Sum.elim K N' k).term.IsCritical B}) →
      BorderFunction F''.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T''.volume)}
    {σ : ∀ i, (∀ k, {B // (Sum.elim N N' k).term.IsCritical B}) →
      BorderFunction (F i).imaginaryForms.jets (Lp (ImaginaryForm 4) 2 (T i).volume)}
    (hσ' : ∀ B, Orients (W'.limitClass Q' 0 B) (σ' B)) (ht' : ∀ B, W'.AreSigns o' 0 B (σ' B))
    (hσ'' : ∀ B, Orients (W''.limitClass Q'' 0 B) (σ'' B))
    (ht'' : ∀ B, W''.AreSigns o'' 0 B (σ'' B))
    (hσ : ∀ i B, Orients ((W i).limitClass (Q i) 0 B) (σ i B))
    (ht : ∀ i B, (W i).AreSigns (o i) 0 B (σ i B)) :
    ∃ χ : ι → ℤ, (∀ i, χ i * χ i = 1) ∧ ∀ (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      MultipliesAlong l (fun i => (X i).pieces (ImaginaryForm 4)
          (h.joinsEnds i).isIdentification_forms_left (h.joinsEnds i).isIdentification_forms_right)
        (fun i => χ i * (-1) ^ (q (fun k => ⟦B (.inl k)⟧) (fun k => ⟦B (.inr k)⟧)
          fun k => ⟦B' (.inr k)⟧).val) (fun i => (W i).limitClass (Q i) 0 (outerLimits B B'))
        (fun i => σ i (outerLimits B B')) (W'.limitClass Q' 0 B) (σ' B) (W''.limitClass Q'' 0 B')
        (σ'' B') := by
  choose τK hK₁ hK₂ using fun k => SliceDatum.exists_areSigns (hK k) (oK k)
  choose τN hN₁ hN₂ using fun k => SliceDatum.exists_areSigns (hN k) (oN k)
  choose τN' hN₁' hN₂' using fun k => SliceDatum.exists_areSigns (hN' k) (oN' k)
  have h₁ := ho'.hasCoherentSigns h.isCylindrical_left (Sum.rec hK hN) (hm' 0) hσ' ht' ha'
    (Sum.rec hdK hdN) (τ := Sum.rec τK τN) (Sum.rec hK₁ hN₁) (Sum.rec hK₂ hN₂)
  have h₂ := ho''.hasCoherentSigns h.isCylindrical_right (Sum.rec hK hN') (hm'' 0) hσ'' ht'' ha''
    (Sum.rec hdK hdN') (τ := Sum.rec τK τN') (Sum.rec hK₁ hN₁') (Sum.rec hK₂ hN₂')
  have hM i := (ho i).hasCoherentSigns (hQ i) (Sum.rec hN hN') (hm i 0) (hσ i) (ht i) (ha i)
    (Sum.rec hdN hdN') (τ := Sum.rec τN τN') (Sum.rec hN₁ hN₁') (Sum.rec hN₂ hN₂')
  have hp' := parity_update_add h.isCylindrical_left (Sum.rec hK hN) (hm' 0) ha'
    (d := (Sum.rec dK dN : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2)) (Sum.rec hdK hdN)
  have hp'' := parity_update_add h.isCylindrical_right (Sum.rec hK hN') (hm'' 0) ha''
    (d := (Sum.rec dK dN' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2)) (Sum.rec hdK hdN')
  have hg {x y w} (hw : AreJoinedLimits (K := K) (N := N) (N' := N')
      (𝓛 := fun N : SliceDatum J => {B // N.term.IsCritical B}) x y w) :
      w = outerLimits x y ∧
        ∀ᶠ i in l, (a i fun k => ⟦w k⟧) = (a' fun k => ⟦x k⟧) + a'' fun k => ⟦y k⟧ := by
    obtain rfl : w = outerLimits x y := funext (Sum.rec hw.left hw.right)
    exact ⟨rfl, eventually_parity_eq h hQ hK hN hN' hm' hm'' hm ha' ha'' ha
      fun k => (hw.joined k).symm⟩
  refine ((areUnions h.tendsto h.joinsEnds h.hasOuterEnds).exists_multipliesAlong
    (𝓛 := fun N : SliceDatum J => {B // N.term.IsCritical B}) h₁ h₂ hM (fun k s t => ⟨rfl, rfl⟩)
    (fun k s t => ⟨rfl, rfl⟩) (fun k s t => ⟨SliceDatum.limitLines_neg_one t s, ?_⟩)
    (fun k b s t T hT => SliceDatum.comp_comp_mem_limitLines hT b) (fun x y w hw => ?_)
    (p₁ := fun B => a' fun j => ⟦B j⟧) (p₂ := fun B => a'' fun j => ⟦B j⟧)
    (hasParity_limitClass h.isCylindrical_left (Sum.rec hK hN) (hm' 0) ha')
    (hasParity_limitClass h.isCylindrical_right (Sum.rec hK hN') (hm'' 0) ha'')
    (e := fun B B' => (-1) ^ (q (fun k => ⟦B (.inl k)⟧) (fun k => ⟦B (.inr k)⟧)
      fun k => ⟦B' (.inr k)⟧).val) (fun x y => neg_one_pow_mul_self _) (fun x y w k t hw =>
        hq.mul_joined hw.joined k t (hp' x (.inl k) t) (hp'' y (.inl k) t))
    (fun x y w k t hw => (hg hw).2.mono fun i hi =>
      hq.mul_left hw.joined hw.left hw.right hi k t (hp' x (.inr k) t))
    (fun x y w k t hw => (hg hw).2.mono fun i hi =>
      hq.mul_right hw.joined hw.left hw.right hi k t)).imp fun χ hχ => ⟨hχ.1, fun B B' hB =>
        hχ.2 B B' (outerLimits B B') ⟨fun k => (hB k).symm, fun _ => rfl, fun _ => rfl⟩⟩
  · exact (if_neg (show ¬(-1 : ℝ) = 1 by norm_num)).trans (if_pos rfl).symm
  · rw [(hg hw).1]
    exact h.isGlueingAlong hQ hK hN hN' hm' hm'' hm (fun k => (hw.joined k).symm) 0

end Signs

/-- **The union law of signs.**  The orientations `o i` of the linearised equations over the whole
manifolds are glued from the orientations `o'` and `o''` over the halves, up to one sign `χ i` for
each neck and the sign of the degree `q` of the limits on the neck and at the outer ends. -/
theorem IsStretching.exists_isGlued [I.Boundaryless] [DecidableEq η] [DecidableEq κ]
    [DecidableEq κ'] (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hQ : ∀ i, (Q i).IsCylindrical (W i)) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) (hm' : ∀ l x, ((Q'.metric l).toFun x).PosDef)
    (hm'' : ∀ l x, ((Q''.metric l).toFun x).PosDef)
    (hm : ∀ i l x, (((Q i).metric l).toFun x).PosDef) {r₁ : η ⊕ κ → ℕ} {r₂ : η ⊕ κ' → ℕ}
    {r : κ ⊕ κ' → ℕ} {dK : ∀ k, (K k).CriticalClass → ZMod 2}
    {dN : ∀ k, (N k).CriticalClass → ZMod 2} {dN' : ∀ k, (N' k).CriticalClass → ZMod 2}
    (hdK : ∀ k, (K k).cylinder.HasParity ((K k).family Unit) fun x =>
      dK k (x (.inl 0)) + dK k (x (.inr 0)))
    (hdN : ∀ k, (N k).cylinder.HasParity ((N k).family Unit) fun x =>
      dN k (x (.inl 0)) + dN k (x (.inr 0)))
    (hdN' : ∀ k, (N' k).cylinder.HasParity ((N' k).family Unit) fun x =>
      dN' k (x (.inl 0)) + dN' k (x (.inr 0)))
    {oK : ∀ k, (K k).Signs} {oN : ∀ k, (N k).Signs} {oN' : ∀ k, (N' k).Signs}
    {o' : ∀ x, Q'.Signs (W'.withLimits x)} {o'' : ∀ x, Q''.Signs (W''.withLimits x)}
    {o : ∀ i x, (Q i).Signs ((W i).withLimits x)}
    (ho' : W'.IsCoherent r₁ (Sum.rec dK dN) (Sum.rec oK oN) Q' o')
    (ho'' : W''.IsCoherent r₂ (Sum.rec dK dN') (Sum.rec oK oN') Q'' o'')
    (ho : ∀ i, (W i).IsCoherent r (Sum.rec dN dN') (Sum.rec oN oN') (Q i) (o i))
    {a' : (∀ k, (Sum.elim K N k).CriticalClass) → ZMod 2} (ha' : W'.HasParity Q' a')
    {a'' : (∀ k, (Sum.elim K N' k).CriticalClass) → ZMod 2} (ha'' : W''.HasParity Q'' a'')
    {q : (∀ k, (K k).CriticalClass) → (∀ k, (N k).CriticalClass) →
      (∀ k, (N' k).CriticalClass) → ZMod 2}
    (hq : IsUnionDegree ε ε' r₁ r₂ r dK dN dN' a' a'' q) :
    ∃ χ : ι → ℤ, (∀ i, χ i * χ i = 1) ∧ ∀ (l₁ : Λ') (l₂ : Λ'')
      (B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B})
      (B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}), (∀ k, B (.inl k) = B' (.inl k)) →
      ∃ U₁ ∈ 𝓝 l₁, ∃ U₂ ∈ 𝓝 l₂, Orientation.IsGlued l (fun i => (X i).pieces (ImaginaryForm 4)
          (h.joinsEnds i).isIdentification_forms_left (h.joinsEnds i).isIdentification_forms_right)
        (fun i _ _ => χ i * (-1) ^ (q (fun k => ⟦B (.inl k)⟧) (fun k => ⟦B (.inr k)⟧)
          fun k => ⟦B' (.inr k)⟧).val)
        (fun i => (W i).nearSigns (o i) (U₁ ×ˢ U₂) (outerLimits B B')) (W'.nearSigns o' U₁ B)
        (W''.nearSigns o'' U₂ B') := by
  choose a ha using fun i => exists_hasParity hE hE' (W i) (Sum.rec hN hN') (hQ i).isAdapted (hm i)
  choose σ' hσ' ht' using exists_areSigns_limitClass h.isCylindrical_left (Sum.rec hK hN) (hm' 0) o'
  choose σ'' hσ'' ht'' using
    exists_areSigns_limitClass h.isCylindrical_right (Sum.rec hK hN') (hm'' 0) o''
  choose σ hσ ht using fun i => exists_areSigns_limitClass (hQ i) (Sum.rec hN hN') (hm i 0) (o i)
  obtain ⟨χ, hχ, h1⟩ := exists_multipliesAlong h hQ hK hN hN' hm' hm'' hm ha' ha'' ha hdK hdN hdN'
    ho' ho'' ho hq hσ' ht' hσ'' ht'' hσ ht
  exact ⟨χ, hχ, fun l₁ l₂ B B' hB => exists_isGlued_of_multipliesAlong h hQ hK hN hN' hm' hm'' hm
    (ht' B) (ht'' B') (fun i => ht i _) hB (h1 B B' hB) l₁ l₂⟩

end FurtherProofs.InstantonKnot.LongNeck
