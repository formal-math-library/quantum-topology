/-
Framed embeddings between open parts of framed manifolds.
-/
import Canon.Lemmas.FactorizationHomology.FramedManifoldEmbedding

/-!
# Open parts of Euclidean space and their translations

A framed embedding cuts down to the parts of its two ends over open sets, as soon as it takes the
first part to the second.  So a translation of `ℝ^n` is a framed embedding between open subsets.

## Main definitions

* `FurtherTheory.OpenParts.cut`: an embedding between open parts.
* `FurtherTheory.OpenParts.part`, `translate`: open subsets of `ℝ^n` and their translations.
* `FurtherTheory.OpenParts.interval`, `shift`: intervals of the line and their translations.
-/

open Topology FactorizationHomology
open scoped unitInterval

noncomputable section

namespace FurtherTheory.OpenParts

variable {n : ℕ} {M N : FramedManifold n} {U W : Set (Inf n)}

/-- A point of an open part as a point of the manifold. -/
def whole (hU : IsOpen U) : C((M.restrict U hU).support, M.support) :=
  ⟨fun p => ⟨p, ((M.mem_support_restrict_iff hU _).1 p.2).1⟩, continuous_subtype_val.subtype_mk _⟩

theorem isOpenEmbedding_whole (hU : IsOpen U) :
    IsOpenEmbedding (whole hU : (M.restrict U hU).support → M.support) := by
  refine ⟨.of_comp (whole hU).continuous continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
  have e : Set.range (whole hU : (M.restrict U hU).support → M.support) = Subtype.val ⁻¹' U :=
    Set.ext fun q => ⟨fun ⟨p, hp⟩ => hp ▸ ((M.mem_support_restrict_iff hU _).1 p.2).2,
      fun hq => ⟨⟨q, (M.mem_support_restrict_iff hU _).2 ⟨q.2, hq⟩⟩, rfl⟩⟩
  rw [e]
  exact hU.preimage continuous_subtype_val

/-- A framed embedding, cut down to open parts of its ends. -/
def cut (e : Emb1 (Sum.inr M : Piece n) (Sum.inr N)) (hU : IsOpen U) (hW : IsOpen W)
    (h : ∀ p : M.support, (p : Inf n) ∈ U → ((e.map p : N.support) : Inf n) ∈ W) :
    Emb1 (Sum.inr (M.restrict U hU) : Piece n) (Sum.inr (N.restrict W hW)) :=
  ⟨(⟨fun p => ⟨(e.map (whole hU p) : N.support), (N.mem_support_restrict_iff hW _).2
        ⟨(e.map (whole hU p) : N.support).2,
          h _ ((M.mem_support_restrict_iff hU _).1 p.2).2⟩⟩,
      (continuous_subtype_val.comp (e.map.comp (whole hU)).continuous).subtype_mk _⟩,
    e.path.comp ((whole hU).prodMap (ContinuousMap.id _))), by
    obtain ⟨ho, h₀, hch⟩ := e.2
    refine ⟨.of_comp (g := (whole hW : (N.restrict W hW).support → N.support)) _
      (isOpenEmbedding_whole hW) ?_, fun p => h₀ (whole hU p), fun r V f g hV hf hg => ?_⟩
    · exact IsOpenEmbedding.comp (f := (whole hU : (M.restrict U hU).support → M.support)) ho
        (isOpenEmbedding_whole hU)
    · obtain ⟨s, f', hf', hy⟩ := hch r V f (fun y => whole hU (g y)) hV hf hg
      exact ⟨s, f', hf', fun y => ⟨(hy y).1, fun v w hw => ⟨(hy y).2 v w hw.1,
        h _ ((M.mem_support_restrict_iff hU _).1 (g y).2).2⟩⟩⟩⟩

/-- An open subset of `ℝ^n` with the framing of `ℝ^n`. -/
def part (V : Set (Fin n → ℝ)) (hV : IsOpen V) : FramedManifold n :=
  (FramedManifold.lin (1 : GLn n)).restrict (Prod.snd ⁻¹' V) (hV.preimage continuous_snd)

theorem mem_part {V : Set (Fin n → ℝ)} {hV : IsOpen V} {y : Inf n} (hy : y ∈ (part V hV).support) :
    y.2 ∈ V :=
  ((FramedManifold.mem_support_restrict_iff _ _ _).1 hy).2

theorem exists_mem_part {V : Set (Fin n → ℝ)} (hV : IsOpen V) {x : Fin n → ℝ} (hx : x ∈ V) :
    ∃ p : (part V hV).support, (p : Inf n).2 = x :=
  ⟨⟨((FrGraph.linHomeomorph ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) x).1,
    (FramedManifold.mem_support_restrict_iff _ (hV.preimage continuous_snd) _).2
      ⟨Subtype.prop _, hx⟩⟩, rfl⟩

/-- A translation between open subsets of `ℝ^n`. -/
def translate {V W : Set (Fin n → ℝ)} (hV : IsOpen V) (hW : IsOpen W) (c : Fin n → ℝ)
    (h : ∀ x ∈ V, x + c ∈ W) : Emb1 (Sum.inr (part V hV) : Piece n) (Sum.inr (part W hW)) :=
  cut (Emb1.translate c) _ _ fun _ hp => h _ hp

theorem translate_map {V W : Set (Fin n → ℝ)} (hV : IsOpen V) (hW : IsOpen W) (c : Fin n → ℝ)
    (h : ∀ x ∈ V, x + c ∈ W) (p : (part V hV).support) :
    (((translate hV hW c h).map p : (part W hW).support) : Inf n).2 = (p : Inf n).2 + c :=
  rfl

/-- Translations between open subsets depend continuously on the vector. -/
theorem continuous_translate {X : Type*} [TopologicalSpace X] {V W : Set (Fin n → ℝ)}
    (hV : IsOpen V) (hW : IsOpen W) {c : X → Fin n → ℝ} (hc : Continuous c)
    (h : ∀ s, ∀ x ∈ V, x + c s ∈ W) : Continuous fun s => translate hV hW (c s) (h s) := by
  have ht := Emb1.continuous_iff.1 (Emb1.continuous_translate.comp hc)
  exact Emb1.continuous_iff.2 ⟨(continuous_subtype_val.comp (ht.1.comp
    (continuous_fst.prodMk ((whole _).continuous.comp continuous_snd)))).subtype_mk _,
    ht.2.comp (continuous_fst.prodMk
      (((whole _).prodMap (ContinuousMap.id _)).continuous.comp continuous_snd))⟩

theorem translate_zero {V : Set (Fin n → ℝ)} (hV : IsOpen V) (h : ∀ x ∈ V, x + 0 ∈ V) :
    translate hV hV 0 h = Emb1.id _ := by
  refine Emb1.ext (ContinuousMap.ext fun p => Subtype.ext ?_) rfl
  refine (congrArg (fun y => ((FrGraph.linHomeomorph
    ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) y : Inf n)) (add_zero _)).trans ?_
  exact congrArg Subtype.val (Homeomorph.apply_symm_apply _ (whole _ p))

theorem isOpen_interval (a b : ℝ) : IsOpen {x : Fin 1 → ℝ | a < x 0 ∧ x 0 < b} :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const)

/-- The interval from `a` to `b` with the framing of the line. -/
def interval (a b : ℝ) : FramedManifold 1 :=
  part {x | a < x 0 ∧ x 0 < b} (isOpen_interval a b)

theorem mem_interval {a b : ℝ} {y : Inf 1} (hy : y ∈ (interval a b).support) :
    a < y.2 0 ∧ y.2 0 < b :=
  mem_part hy

theorem exists_mem_interval {a b t : ℝ} (ha : a < t) (hb : t < b) :
    ∃ p : (interval a b).support, (p : Inf 1).2 = fun _ => t :=
  ⟨⟨((FrGraph.linHomeomorph ((1 : GLn 1) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))) fun _ => t).1,
    (FramedManifold.mem_support_restrict_iff _ ((isOpen_interval a b).preimage continuous_snd) _).2
      ⟨Subtype.prop _, ha, hb⟩⟩, rfl⟩

/-- The translation of the interval from `a` to `b` by `c`. -/
def shift (a b c : ℝ) :
    Emb1 (Sum.inr (interval a b) : Piece 1) (Sum.inr (interval (a + c) (b + c))) :=
  translate _ _ (fun _ => c) fun _ h => ⟨add_lt_add_left h.1 c, add_lt_add_left h.2 c⟩

theorem shift_map {a b c : ℝ} (p : (interval a b).support) :
    (((shift a b c).map p : (interval (a + c) (b + c)).support) : Inf 1).2 0 =
      (p : Inf 1).2 0 + c :=
  rfl

end FurtherTheory.OpenParts
