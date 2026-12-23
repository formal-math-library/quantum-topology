/-
Vector fields of a closed three-manifold glued from fields on closed pieces.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.EulerStructure.PunctureMove
import Canon.Lemmas.Manifold.TangentExtension
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Gluing vector fields along walls

Let finitely many closed pieces of a closed three-manifold meet in a closed set, the wall, and let
`W` be a vector field.  Fields `a i` on the pieces are glued to `(1 - g) a i + g W`, where the
function `g` is one on the wall and zero away from it.  The class of the gluing does not depend on
`g`, and homotopies of the fields off one point, never opposite to `W` on the wall, give homologous
gluings.

## Main definitions

* `FurtherTheory.ChargeChern.IsPieces`: the pieces and their wall.
* `FurtherTheory.ChargeChern.glue`: the glued field.
* `FurtherTheory.ChargeChern.IsCut`: the functions that fields may be glued with.

## Main results

* `FurtherTheory.ChargeChern.exists_isCut`: there are such functions.
* `FurtherTheory.ChargeChern.homologous_glue`: homotopic fields have homologous gluings.
-/

open scoped Manifold ContDiff Topology
open Set SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {R : ι → Set M} {S : Set M}

/-- The closed sets `R i` cover the space and meet only in the closed set `S`. -/
structure IsPieces (R : ι → Set M) (S : Set M) : Prop where
  /-- The pieces are closed. -/
  isClosed (i : ι) : IsClosed (R i)
  /-- The wall is closed. -/
  isClosed_wall : IsClosed S
  /-- The pieces cover the space. -/
  exists_mem (x : M) : ∃ i, x ∈ R i
  /-- Different pieces meet in the wall. -/
  mem_wall {i j : ι} {x : M} (hi : x ∈ R i) (hj : x ∈ R j) (hij : i ≠ j) : x ∈ S

open Classical in
/-- The field `(1 - g) a i + g W` on the piece `R i`. -/
def glue (R : ι → Set M) (g : M → ℝ) (a : ι → ∀ x : M, TangentSpace (𝓡 3) x)
    (W : ∀ x : M, TangentSpace (𝓡 3) x) (x : M) : TangentSpace (𝓡 3) x :=
  if h : ∃ i, x ∈ R i then (1 - g x) • a h.choose x + g x • W x else 0

omit [IsManifold (𝓡 3) ∞ M] in
/-- The glued field on a piece. -/
theorem glue_apply (h : IsPieces R S) {g : M → ℝ} (hg : ∀ x ∈ S, g x = 1)
    (a : ι → ∀ x : M, TangentSpace (𝓡 3) x) (W : ∀ x : M, TangentSpace (𝓡 3) x) {i : ι} {x : M}
    (hx : x ∈ R i) : glue R g a W x = (1 - g x) • a i x + g x • W x := by
  have he : ∃ i, x ∈ R i := ⟨i, hx⟩
  refine (dif_pos he).trans ?_
  by_cases hi : he.choose = i
  · rw [hi]
  · rw [hg x (h.mem_wall he.choose_spec hx hi), sub_self, zero_smul, zero_smul]

/-- The fields `a i` may be glued with the function `g`: it is one exactly on the wall, and where it
does not vanish no `a i` is opposite to `W`. -/
structure IsCut (R : ι → Set M) (S : Set M) (a : ι → ∀ x : M, TangentSpace (𝓡 3) x)
    (W : ∀ x : M, TangentSpace (𝓡 3) x) (g : M → ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous g
  /-- Its values are between zero and one. -/
  mem_Icc (x : M) : g x ∈ Icc (0 : ℝ) 1
  /-- It is one exactly on the wall. -/
  eq_one_iff (x : M) : g x = 1 ↔ x ∈ S
  /-- Where it does not vanish the segment from `a i` to `W` misses zero. -/
  segment_ne_zero {i : ι} {x : M} (hx : x ∈ R i) (hg : g x ≠ 0) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    (1 - β) • a i x + β • W x ≠ 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A function on a subset of a product is continuous when it is on the parts over finitely many
closed sets that cover the space. -/
theorem continuousOn_prod_of_pieces [Finite ι] (h : IsPieces R S) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set M} {f : X × M → Y}
    (hf : ∀ i, ContinuousOn f (A ×ˢ (R i ∩ B))) : ContinuousOn f (A ×ˢ B) := by
  have hU : A ×ˢ B = ⋃ i, A ×ˢ (R i ∩ B) := by
    rw [← prod_iUnion, ← iUnion_inter, iUnion_eq_univ_iff.2 h.exists_mem, univ_inter]
  intro z hz
  rw [hU, ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
  intro i
  by_cases hi : z.2 ∈ R i
  · exact hf i z ⟨hz.1, hi, hz.2⟩
  · rw [Filter.tendsto_congr' (f₂ := f) .rfl,
      notMem_closure_iff_nhdsWithin_eq_bot.1 fun hc => hi ?_]
    · exact Filter.tendsto_bot
    · exact (closure_minimal (fun p hp => hp.2.1) ((h.isClosed i).preimage continuous_snd) hc :)

/-- **Homotopies of the pieces.**  A homotopy of fields on the pieces off one point, of the field
`W` and of the function `g` joins the gluings. -/
theorem homologous_of_homotopy_pieces [T2Space M] [Finite ι] (h : IsPieces R S) (x₀ : M)
    {γ : ℝ → M → ℝ} (hγ : ContinuousOn (fun p : ℝ × M => γ p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hγS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, γ t x = 1)
    {F : ℝ → ι → ∀ x : M, TangentSpace (𝓡 3) x} {W : ℝ → ∀ x : M, TangentSpace (𝓡 3) x}
    (hF : ∀ i, ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 i p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ (R i ∩ {x₀}ᶜ)))
    (hW : ContinuousOn (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ univ))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ R i, x ≠ x₀ →
      (1 - γ t x) • F t i x + γ t x • W t x ≠ 0)
    {u v : ∀ x : M, TangentSpace (𝓡 3) x} (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) (hu' : ∀ x ≠ x₀, glue R (γ 0) (F 0) (W 0) x = u x)
    (hv' : ∀ x ≠ x₀, glue R (γ 1) (F 1) (W 1) x = v x) : Homologous (𝓡 3) u v := by
  have hap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ R i,
      glue R (γ t) (F t) (W t) x = (1 - γ t x) • F t i x + γ t x • W t x :=
    fun t ht i x hx => glue_apply h (hγS t ht) _ _ hx
  refine homologous_of_homotopy_off_point hu hv x₀ (F := fun t => glue R (γ t) (F t) (W t))
    (continuousOn_prod_of_pieces h fun i => ?_) (fun t ht x hx => ?_)
    fun x hx => ⟨hu' x hx, hv' x hx⟩
  · have hsub : Icc (0 : ℝ) 1 ×ˢ (R i ∩ {x₀}ᶜ) ⊆ Icc 0 1 ×ˢ univ := prod_mono subset_rfl
      (subset_univ _)
    refine (Manifold.continuousOn_tangent_smul_add_smul (a := fun p => 1 - γ p.1 p.2) (hF i)
      (hW.mono hsub) (continuousOn_const.sub (hγ.mono hsub)) (hγ.mono hsub)).congr fun p hp => ?_
    exact congrArg (fun w => (⟨p.2, w⟩ : TangentBundle (𝓡 3) M)) (hap p.1 hp.1 i p.2 hp.2.1)
  · obtain ⟨i, hi⟩ := h.exists_mem x
    simpa only [hap t ht i x hi] using hne t ht i x hi hx

/-- **Fields are glued near the wall.**  For a homotopy of fields on the pieces off one point, never
opposite to `W` on the wall, one function glues all of them; it vanishes off a given neighbourhood
of the wall. -/
theorem exists_isCut [CompactSpace M] [TopologicalSpace.MetrizableSpace M] [Finite ι]
    (h : IsPieces R S) {x₀ : M} (hx₀ : x₀ ∉ S) {F : ℝ → ι → ∀ x : M, TangentSpace (𝓡 3) x}
    {W : ℝ → ∀ x : M, TangentSpace (𝓡 3) x}
    (hF : ∀ i, ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 i p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ (R i ∩ {x₀}ᶜ)))
    (hW : ContinuousOn (fun p : ℝ × M => (⟨p.2, W p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ univ))
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ R i, x ∈ S → ∀ β ∈ Icc (0 : ℝ) 1,
      (1 - β) • F t i x + β • W t x ≠ 0) {Q : Set M} (hQ : IsOpen Q) (hSQ : S ⊆ Q) :
    ∃ g : M → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, IsCut R S (F t) (W t) g) ∧ (∀ x ∉ Q, g x = 0) ∧
      g x₀ = 0 := by
  obtain ⟨V, hV, hSV, hVQ⟩ := normal_exists_closure_subset h.isClosed_wall
    (hQ.inter (isOpen_compl_singleton (x := x₀))) fun x hx => ⟨hSQ hx, fun e => hx₀ (e ▸ hx)⟩
  let K : ι → Set (ℝ × ℝ × M) := fun i => Icc 0 1 ×ˢ (Icc 0 1 ×ˢ (R i ∩ closure V))
  have hK : ∀ i, IsCompact (K i) := fun i => isCompact_Icc.prod (isCompact_Icc.prod
    ((h.isClosed i).inter isClosed_closure).isCompact)
  let σ : ∀ i, ∀ z : K i, TangentSpace (𝓡 3) z.1.2.2 := fun i z =>
    (1 - z.1.1) • F z.1.2.1 i z.1.2.2 + z.1.1 • W z.1.2.1 z.1.2.2
  have hσ : ∀ i, Continuous fun z : K i => (⟨z.1.2.2, σ i z⟩ : TangentBundle (𝓡 3) M) := by
    intro i
    have h1 : Continuous fun z : K i => z.1.2 := continuous_snd.comp continuous_subtype_val
    refine Manifold.continuous_tangent_smul_add_smul (p := fun z : K i => z.1.2.2)
      (σ := fun z => F z.1.2.1 i z.1.2.2) (τ := fun z => W z.1.2.1 z.1.2.2)
      (a := fun z => 1 - z.1.1) (b := fun z => z.1.1) ?_ ?_ ?_ ?_
    · exact (hF i).comp_continuous h1 fun z => ⟨z.2.2.1, z.2.2.2.1, (hVQ z.2.2.2.2).2⟩
    · exact hW.comp_continuous h1 fun z => ⟨z.2.2.1, mem_univ _⟩
    · exact continuous_const.sub (continuous_fst.comp continuous_subtype_val)
    · exact continuous_fst.comp continuous_subtype_val
  let C : ι → Set M := fun i => (fun z : K i => z.1.2.2) '' {z | σ i z = 0}
  have hC : ∀ i, IsClosed (C i) := fun i => by
    have := isCompact_iff_compactSpace.1 (hK i)
    have h0 : IsClosed {z : K i | σ i z = 0} := by
      have := (Manifold.isOpen_setOf_tangent_ne_zero (hσ i)).isClosed_compl
      simpa only [compl_ofPred, not_not] using this
    exact (h0.isCompact.image (by fun_prop)).isClosed
  have hN : IsOpen (V ∩ ⋂ i, (C i)ᶜ) := hV.inter (isOpen_iInter_of_finite fun i =>
    (hC i).isOpen_compl)
  have hSN : S ⊆ V ∩ ⋂ i, (C i)ᶜ := by
    refine fun x hx => ⟨hSV hx, mem_iInter.2 fun i => ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact hseg _ z.2.2.1 i _ z.2.2.2.1 hx _ z.2.1 hz
  obtain ⟨f, hf1, hf0, -, hf⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    h.isClosed_wall.isCompact h.isClosed_wall.isGδ hN.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hSN)
  refine ⟨f, fun t ht => ⟨f.continuous, hf, fun x => ?_, fun {i x} hx hfx β hβ h0 => ?_⟩,
    fun x hx => hf0 fun hxN => hx (hVQ (subset_closure hxN.1)).1,
    hf0 fun hxN => (hVQ (subset_closure hxN.1)).2 rfl⟩
  · rw [hf1]
    rfl
  · have hxN : x ∈ V ∩ ⋂ i, (C i)ᶜ := by
      by_contra hn
      exact hfx (hf0 hn)
    exact mem_iInter.1 hxN.2 i ⟨⟨(β, t, x), hβ, ht, hx, subset_closure hxN.1⟩, h0, rfl⟩

/-- The fields `a i` are continuous and without zeros on the pieces. -/
def IsPieceField (R : ι → Set M) (a : ι → ∀ x : M, TangentSpace (𝓡 3) x) : Prop :=
  ∀ i, ContinuousOn (fun x => (⟨x, a i x⟩ : TangentBundle (𝓡 3) M)) (R i) ∧ ∀ x ∈ R i, a i x ≠ 0

variable {a b : ι → ∀ x : M, TangentSpace (𝓡 3) x} {W W' : ∀ x : M, TangentSpace (𝓡 3) x}
  {g g' : M → ℝ}

/-- The combinations `(1 - g) a i + g W` have no zeros. -/
theorem IsCut.ne_zero (hg : IsCut R S a W g) (ha : IsPieceField R a) {i : ι} {x : M}
    (hx : x ∈ R i) : (1 - g x) • a i x + g x • W x ≠ 0 := by
  by_cases h0 : g x = 0
  · simpa [h0] using (ha i).2 x hx
  · exact hg.segment_ne_zero hx h0 (hg.mem_Icc x)

/-- The gluing is a continuous field without zeros. -/
theorem isRelativeVectorField_glue [Finite ι] (h : IsPieces R S) (hg : IsCut R S a W g)
    (ha : IsPieceField R a) (hW : Continuous fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) :
    IsRelativeVectorField (𝓡 3) (glue R g a W) := by
  have hap : ∀ i, ∀ x ∈ R i, glue R g a W x = (1 - g x) • a i x + g x • W x :=
    fun i x hx => glue_apply h (fun x hx => (hg.eq_one_iff x).2 hx) _ _ hx
  refine ⟨?_, fun x => ?_, fun x hx => ?_⟩
  · have h1 : ContinuousOn (fun p : Unit × M =>
        (⟨p.2, glue R g a W p.2⟩ : TangentBundle (𝓡 3) M)) (univ ×ˢ univ) :=
      continuousOn_prod_of_pieces h fun i => by
        have h2 : MapsTo (Prod.snd : Unit × M → M) (univ ×ˢ (R i ∩ univ)) (R i) :=
          fun p hp => hp.2.1
        refine (Manifold.continuousOn_tangent_smul_add_smul (a := fun p : Unit × M => 1 - g p.2)
          (b := fun p => g p.2) ((ha i).1.comp continuousOn_snd h2)
          (hW.comp continuous_snd).continuousOn
          (continuous_const.sub (hg.continuous.comp continuous_snd)).continuousOn
          (hg.continuous.comp continuous_snd).continuousOn).congr fun p hp => ?_
        exact congrArg (fun w => (⟨p.2, w⟩ : TangentBundle (𝓡 3) M)) (hap i p.2 hp.2.1)
    rw [univ_prod_univ, continuousOn_univ] at h1
    exact h1.comp (Continuous.prodMk_right ())
  · obtain ⟨i, hi⟩ := h.exists_mem x
    rw [hap i x hi]
    exact hg.ne_zero ha hi
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The product of two functions that fields may be glued with is another one. -/
theorem IsCut.mul (hg : IsCut R S a W g) (h1 : Continuous g') (h2 : ∀ x, g' x ∈ Icc (0 : ℝ) 1)
    (h3 : ∀ x ∈ S, g' x = 1) : IsCut R S a W fun x => g x * g' x where
  continuous := hg.continuous.mul h1
  mem_Icc x := ⟨mul_nonneg (hg.mem_Icc x).1 (h2 x).1,
    mul_le_one₀ (hg.mem_Icc x).2 (h2 x).1 (h2 x).2⟩
  eq_one_iff x := by
    refine ⟨fun h => (hg.eq_one_iff x).1 ((hg.mem_Icc x).2.antisymm ?_), fun h => ?_⟩
    · rw [← h]
      exact mul_le_of_le_one_right (hg.mem_Icc x).1 (h2 x).2
    · rw [(hg.eq_one_iff x).2 h, h3 x h, one_mul]
  segment_ne_zero hx h0 _ hβ := hg.segment_ne_zero hx (left_ne_zero_of_mul h0) hβ

/-- The class of the gluing does not depend on the function. -/
theorem homologous_glue_of_isCut [T2Space M] [Finite ι] (h : IsPieces R S)
    (hg : IsCut R S a W g) (hg' : IsCut R S a W g') (ha : IsPieceField R a)
    (hW : Continuous fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) :
    Homologous (𝓡 3) (glue R g a W) (glue R g' a W) := by
  intro x₀
  refine homologous_of_homotopy_pieces h x₀ (γ := fun t x => (1 - t) * g x + t * g' x)
    (F := fun _ => a) (W := fun _ => W) ?_ ?_ (fun i => ?_)
    (hW.comp continuous_snd).continuousOn ?_ (isRelativeVectorField_glue h hg ha hW)
    (isRelativeVectorField_glue h hg' ha hW) (fun x _ => by simp) (fun x _ => by simp) x₀
  · have h1 := hg.continuous
    have h2 := hg'.continuous
    fun_prop
  · intro t _ x hx
    rw [(hg.eq_one_iff x).2 hx, (hg'.eq_one_iff x).2 hx]
    ring
  · exact (ha i).1.comp continuousOn_snd fun p hp => hp.2.1
  · intro t ht i x hx _
    have h1 := hg.mem_Icc x
    have h2 := hg'.mem_Icc x
    have hm : (1 - t) * g x + t * g' x ∈ Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) h1 h2 (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    by_cases h0 : g x = 0
    · by_cases h0' : g' x = 0
      · simpa [h0, h0'] using (ha i).2 x hx
      · exact hg'.segment_ne_zero hx h0' hm
    · exact hg.segment_ne_zero hx h0 hm

/-- **The gluing depends on the classes of the fields.**  Fields on the pieces that are homotopic
off one point, with moving `W` and never opposite to it on the wall, have homologous gluings. -/
theorem homologous_glue [CompactSpace M] [TopologicalSpace.MetrizableSpace M] [Finite ι]
    (h : IsPieces R S) {x₀ : M} (hx₀ : x₀ ∉ S) {F : ℝ → ι → ∀ x : M, TangentSpace (𝓡 3) x}
    {V : ℝ → ∀ x : M, TangentSpace (𝓡 3) x}
    (hF : ∀ i, ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 i p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ (R i ∩ {x₀}ᶜ)))
    (hV : Continuous fun p : ℝ × M => (⟨p.2, V p.1 p.2⟩ : TangentBundle (𝓡 3) M))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ R i, x ≠ x₀ → F t i x ≠ 0)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ R i, x ∈ S → ∀ β ∈ Icc (0 : ℝ) 1,
      (1 - β) • F t i x + β • V t x ≠ 0)
    (hF0 : ∀ i, ∀ x ∈ R i, x ≠ x₀ → F 0 i x = a i x)
    (hF1 : ∀ i, ∀ x ∈ R i, x ≠ x₀ → F 1 i x = b i x)
    (ha : IsPieceField R a) (hb : IsPieceField R b) (hg : IsCut R S a (V 0) g)
    (hg' : IsCut R S b (V 1) g') :
    Homologous (𝓡 3) (glue R g a (V 0)) (glue R g' b (V 1)) := by
  have hVt : ∀ t, Continuous fun x => (⟨x, V t x⟩ : TangentBundle (𝓡 3) M) :=
    fun t => hV.comp (Continuous.prodMk_right t)
  obtain ⟨k, hk, -, hk0⟩ := exists_isCut h hx₀ hF hV.continuousOn hseg isOpen_univ (subset_univ S)
  have hk' : ∀ {c : ι → ∀ x : M, TangentSpace (𝓡 3) x} {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ∀ x ∈ R i, x ≠ x₀ → F t i x = c i x) → IsCut R S c (V t) k := fun {c t} ht hc =>
    ⟨(hk t ht).continuous, (hk t ht).mem_Icc, (hk t ht).eq_one_iff, fun {i x} hx hkx β hβ => by
      rw [← hc i x hx fun e => hkx (e ▸ hk0)]
      exact (hk t ht).segment_ne_zero hx hkx hβ⟩
  have h0 := hk' ⟨le_rfl, zero_le_one⟩ hF0
  have h1 := hk' ⟨zero_le_one, le_rfl⟩ hF1
  refine ((homologous_glue_of_isCut h hg h0 ha (hVt 0)).trans ?_).trans
    (homologous_glue_of_isCut h h1 hg' hb (hVt 1))
  have hkS : ∀ x ∈ S, k x = 1 := fun x hx => (h0.eq_one_iff x).2 hx
  refine homologous_of_homotopy_pieces h x₀ (γ := fun _ => k) (F := F) (W := V)
    (h0.continuous.comp continuous_snd).continuousOn (fun _ _ => hkS) hF hV.continuousOn
    (fun t ht i x hx hxx => ?_) (isRelativeVectorField_glue h h0 ha (hVt 0))
    (isRelativeVectorField_glue h h1 hb (hVt 1)) (fun x hx => ?_) fun x hx => ?_
  · by_cases hkx : k x = 0
    · simpa [hkx] using hne t ht i x hx hxx
    · exact (hk t ht).segment_ne_zero hx hkx ((hk t ht).mem_Icc x)
  · obtain ⟨i, hi⟩ := h.exists_mem x
    rw [glue_apply h hkS _ _ hi, glue_apply h hkS _ _ hi, hF0 i x hi hx]
  · obtain ⟨i, hi⟩ := h.exists_mem x
    rw [glue_apply h hkS _ _ hi, glue_apply h hkS _ _ hi, hF1 i x hi hx]

end FurtherTheory.ChargeChern
