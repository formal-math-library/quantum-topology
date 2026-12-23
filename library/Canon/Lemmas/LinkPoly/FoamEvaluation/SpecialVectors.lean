/-
Colour vectors with values for the pigments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColourSpecialise

/-!
# Colour vectors with values for the pigments

If the pigments have different values, the entries of colour vectors have values too. For a web with
an integral splitting, such as a brick web, these vectors span all functions on the colourings.

* `GlFoam.colourVector_mem_specialisable`, `GlFoam.colourCovector_mem_specialisable`: the values.
* `GlFoam.HasIntegralSplitting.span_homogeneous_eq_top`, `GlFoam.HasIntegralSplitting.span_eq_top`:
  the spans.
* `GlFoam.Brick.span_family_eq_top`: the spans in terms of height families.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween
open MvPolynomial (X)

variable {N : ℕ} {L : Type*} [Field L] {φ : MvPolynomial (Fin N) ℤ →+* L} {Γ : PlaneWeb}

/-- The entries of colour vectors have values. -/
theorem colourVector_mem_specialisable (hφ : Function.Injective fun i : Fin N => φ (X i))
    (F : FoamBetween PlaneWeb.empty Γ) (γ : Fin Γ.numEdges → Finset (Fin N)) :
    colourVector N F γ ∈ specialisable φ := by
  refine sum_mem fun c _ => mul_mem (algebraMap_mem_specialisable φ _) ?_
  by_cases h : IsFillable (F.topPigments c)
  · exact (isSpecialUnit_lowerWeight hφ F c h).1
  · rw [lowerWeight, dif_neg h]
    exact zero_mem _

/-- The entries of colour covectors have values. -/
theorem colourCovector_mem_specialisable (hφ : Function.Injective fun i : Fin N => φ (X i))
    (G : FoamBetween Γ PlaneWeb.empty) (γ : Fin Γ.numEdges → Finset (Fin N)) :
    colourCovector N G γ ∈ specialisable φ := by
  refine sum_mem fun c _ => mul_mem (algebraMap_mem_specialisable φ _) ?_
  by_cases h : IsFillable (G.bottomPigments c)
  · exact (isSpecialUnit_upperWeight hφ G c h).1
  · rw [upperWeight, dif_neg h]
    exact zero_mem _

/-- Values of sums. -/
theorem specialValue_add {x y : RatFunInt N} (hx : x ∈ specialisable φ) (hy : y ∈ specialisable φ) :
    specialValue φ (x + y) = specialValue φ x + specialValue φ y :=
  (specialiseHom φ).map_add ⟨x, hx⟩ ⟨y, hy⟩

/-- The vectors of a span of vectors with values have values, which are combinations of theirs. -/
theorem specialValue_mem_span {ι κ : Type*} {S : Set (ι → RatFunInt N)} {v : κ → ι → RatFunInt N}
    (hv : ∀ k i, v k i ∈ specialisable φ)
    (hS : ∀ x ∈ S, ∃ (p : SymPoly N ℤ) (k : κ), x = fun i => algebraMap _ _ p * v k i)
    {x : ι → RatFunInt N} (hx : x ∈ Submodule.span ℤ S) : (∀ i, x i ∈ specialisable φ) ∧
      (fun i => specialValue φ (x i)) ∈
        Submodule.span L (Set.range fun k i => specialValue φ (v k i)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, k, rfl⟩ := hS x hx
    have hp : algebraMap (SymPoly N ℤ) (RatFunInt N) p ∈ specialisable φ :=
      algebraMap_mem_specialisable φ p.1
    refine ⟨fun i => mul_mem hp (hv k i), ?_⟩
    simp only [specialValue_mul hp (hv k _)]
    exact Submodule.smul_mem _ (specialValue φ (algebraMap (SymPoly N ℤ) (RatFunInt N) p))
      (Submodule.subset_span ⟨k, rfl⟩)
  | zero =>
    refine ⟨fun i => zero_mem _, ?_⟩
    have h0 : specialValue φ (0 : RatFunInt N) = 0 := by simpa using specialValue_algebraMap φ 0
    simp only [Pi.zero_apply, h0]
    exact zero_mem _
  | add x y _ _ hx hy =>
    refine ⟨fun i => add_mem (hx.1 i) (hy.1 i), ?_⟩
    simp only [Pi.add_apply, specialValue_add (hx.1 _) (hy.1 _)]
    exact add_mem hx.2 hy.2
  | smul a x _ hx =>
    have ha : (a : RatFunInt N) ∈ specialisable φ := intCast_mem _ a
    refine ⟨fun i => zsmul_mem (hx.1 i) a, ?_⟩
    simp only [Pi.smul_apply, zsmul_eq_mul, specialValue_mul ha (hx.1 _)]
    exact Submodule.smul_mem _ (specialValue φ (a : RatFunInt N)) hx.2

/-- The values of a sum. -/
theorem specialValue_sum {ι : Type*} {s : Finset ι} {x : ι → RatFunInt N}
    (hx : ∀ i ∈ s, x i ∈ specialisable φ) :
    specialValue φ (∑ i ∈ s, x i) = ∑ i ∈ s, specialValue φ (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specialValue_algebraMap φ 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      ← ih fun j hj => hx j (Finset.mem_insert_of_mem hj),
      specialValue_add (hx i (Finset.mem_insert_self i s))
        (sum_mem fun j hj => hx j (Finset.mem_insert_of_mem hj))]

/-- **Colour vectors and covectors of homogeneous foams span.** If the pigments have different
values, the colour vectors of foams with homogeneous decorations into a web with an integral
splitting span all functions on the colourings, and so do the colour covectors of such foams out of
it. -/
theorem HasIntegralSplitting.span_homogeneous_eq_top (h : HasIntegralSplitting N Γ)
    (hφ : Function.Injective fun i : Fin N => φ (X i)) :
    Submodule.span L (Set.range fun
        (F : {F : FoamBetween PlaneWeb.empty Γ // F.toDecoratedFoam.IsHomogeneous})
        (γ : {γ // γ ∈ Γ.colourings N}) => specialValue φ (colourVector N F.1 γ.1)) = ⊤ ∧
      Submodule.span L (Set.range fun
        (G : {G : FoamBetween Γ PlaneWeb.empty // G.toDecoratedFoam.IsHomogeneous})
        (γ : {γ // γ ∈ Γ.colourings N}) => specialValue φ (colourCovector N G.1 γ.1)) = ⊤ := by
  classical
  obtain ⟨n, d, C, Y, hC, hY, hCY⟩ := h
  have hv : ∀ (F : {F : FoamBetween PlaneWeb.empty Γ // F.toDecoratedFoam.IsHomogeneous})
      (γ : {γ // γ ∈ Γ.colourings N}), colourVector N F.1 γ.1 ∈ specialisable φ := fun F γ =>
    colourVector_mem_specialisable hφ F.1 γ.1
  have hw : ∀ (G : {G : FoamBetween Γ PlaneWeb.empty // G.toDecoratedFoam.IsHomogeneous})
      (γ : {γ // γ ∈ Γ.colourings N}), colourCovector N G.1 γ.1 ∈ specialisable φ := fun G γ =>
    colourCovector_mem_specialisable hφ G.1 γ.1
  have hr := fun a => specialValue_mem_span (L := L) hv
    (by rintro x ⟨p, k, F, -, hF, -, e⟩; exact ⟨p, ⟨F, hF⟩, e⟩) (hY a)
  have hc := fun a => specialValue_mem_span (L := L) hw
    (by rintro x ⟨p, k, G, -, hG, -, e⟩; exact ⟨p, ⟨G, hG⟩, e⟩) (hC a)
  have key : (C.map (specialValue φ)) * Y.map (specialValue φ) = 1 := Matrix.ext fun γ γ' => by
    have e := congrFun (congrFun hCY γ) γ'
    rw [Matrix.mul_apply] at e ⊢
    simp only [Matrix.map_apply, ← specialValue_mul ((hc _).1 γ) ((hr _).1 γ')]
    rw [← specialValue_sum fun a _ => mul_mem ((hc a).1 γ) ((hr a).1 γ'), e, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs
    · simpa using specialValue_algebraMap φ 1
    · simpa using specialValue_algebraMap φ 0
  refine ⟨Submodule.eq_top_iff'.2 fun f => ?_, Submodule.eq_top_iff'.2 fun f => ?_⟩
  · rw [← Matrix.vecMul_one f, ← key, ← Matrix.vecMul_vecMul, Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hr a).2
  · rw [← Matrix.one_mulVec f, ← key, ← Matrix.mulVec_mulVec, Matrix.mulVec_eq_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (hc a).2

/-- **Colour vectors and covectors span.** If the pigments have different values, the colour vectors
of foams into a web with an integral splitting span all functions on the colourings, and so do the
colour covectors of foams out of it. -/
theorem HasIntegralSplitting.span_eq_top (h : HasIntegralSplitting N Γ)
    (hφ : Function.Injective fun i : Fin N => φ (X i)) :
    Submodule.span L (Set.range fun (F : FoamBetween PlaneWeb.empty Γ)
        (γ : {γ // γ ∈ Γ.colourings N}) => specialValue φ (colourVector N F γ.1)) = ⊤ ∧
      Submodule.span L (Set.range fun (G : FoamBetween Γ PlaneWeb.empty)
        (γ : {γ // γ ∈ Γ.colourings N}) => specialValue φ (colourCovector N G γ.1)) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := h.span_homogeneous_eq_top hφ
  exact ⟨top_le_iff.1 (h₁.symm.le.trans (Submodule.span_mono
    (Set.range_subset_iff.2 fun F => ⟨F.1, rfl⟩))), top_le_iff.1 (h₂.symm.le.trans
      (Submodule.span_mono (Set.range_subset_iff.2 fun G => ⟨G.1, rfl⟩)))⟩

namespace Brick

variable {H : ℤ × ℤ →₀ ℤ}

/-- Vectors that span all functions on the colourings of a brick web, times factors, span all
functions on its families of heights. -/
theorem span_family_eq_top {κ : Type*} {v : κ → {γ // γ ∈ (web H).colourings N} → L}
    (hv : Submodule.span L (Set.range v) = ⊤) {w : HeightFamily H N → L} (hw : ∀ b, w b ≠ 0)
    {v' : κ → HeightFamily H N → L} (h : ∀ k b hb, v' k b = v k ⟨familyColouring H b.1, hb⟩ * w b) :
    Submodule.span L (Set.range v') = ⊤ := by
  classical
  let γ : HeightFamily H N → {γ // γ ∈ (web H).colourings N} := fun b => ⟨familyColouring H b.1,
    (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, b.2.isColouring⟩⟩
  have hγ : Function.Injective γ := fun a b e => familyColouring_injective (congrArg Subtype.val e)
  let f : ({γ // γ ∈ (web H).colourings N} → L) →ₗ[L] (HeightFamily H N → L) :=
    LinearMap.pi fun b => w b • LinearMap.proj (γ b)
  have hf : Function.Surjective f := fun x =>
    ⟨Function.extend γ (fun b => x b / w b) 0, funext fun b => by
      simp [f, hγ.extend_apply, mul_div_cancel₀ _ (hw b)]⟩
  have e : Set.range v' = f '' Set.range v := by
    rw [← Set.range_comp]
    congr 1
    funext k b
    exact (h k b (γ b).2).trans (mul_comm _ _)
  rw [e, ← Submodule.map_span, hv, Submodule.map_top, LinearMap.range_eq_top.2 hf]

end Brick

end GlFoam
