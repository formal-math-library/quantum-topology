import Canon.DouglasReutter.PentagonComposition
import Canon.Lemmas.Bicategory.GradedWords.RootBichar
import Canon.Lemmas.Bicategory.GradedWords.TwistedSpherical
import Canon.Lemmas.DouglasReutter.ConstLinePentagon
import Canon.Lemmas.DouglasReutter.LineStateSum

/-!
# The labelling of the 4-simplex by the lines of one degree

In the 2-category of words of graded finite sets the line of one degree `g` can stand on every
triangle of the 4-simplex.  The short side of the pentagon is not zero for this labelling.
-/

namespace Published2.DouglasReutter.LineLabel

open CategoryTheory Bicategory SemistrictMonoidal GradedWords
open _root_.DouglasReutter _root_.DouglasReutter.SimplexLabel
open scoped TensorProduct

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- Over a field the tensor product of two non-zero vectors is not zero. -/
theorem tmul_ne_zero {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[k] w ≠ 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k V, f v ≠ 0 := by
    by_contra! hf
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 hf)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual k W, g w ≠ 0 := by
    by_contra! hg
    exact hw ((Module.forall_dual_apply_eq_zero_iff k w).1 hg)
  intro h0
  have := congrArg (TensorProduct.dualDistrib k V W (f ⊗ₜ[k] g)) h0
  rw [TensorProduct.dualDistrib_apply, map_zero] at this
  exact mul_ne_zero hf hg this

variable {G : Type} [DecidableEq G] [AddCommGroup G] {k : Type} [Field k] (c : Bichar G k)

/-- The labelling with the line of `g` on every triangle. -/
def label (g : G) : SimplexLabel (semistrict c) 4 :=
  ⟨fun _ _ _ => ⟨MonoidalSingleObj.star _, isSimple_deloop _⟩,
    fun _ _ _ _ _ => ⟨(line g : Word G k), simple_line g⟩⟩

/-- The labelling takes its values in the skeleton of the lines. -/
theorem label_isIn (g : G) : (label c g).IsIn (lineSkeleton c) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ => ⟨g, rfl⟩⟩

/-- The line of `g` on the triangle `024`. -/
def short (g : G) : (label c g).ShortLabel (lineSkeleton c) :=
  ⟨(line g : Word G k), g, rfl⟩

/-- The summand of the line of `g` on the short side is not zero. -/
theorem exists_shortSpace_ne_zero (g : G) :
    ∃ x : (label c g).ShortSpace (lineSkeleton c) k true (short c g), x ≠ 0 := by
  have hm : ([(g, 0)] ++ [(g, 0)] : List (G × ℕ)) ∈
      Ix ((line g : Word G k).letters ++ (line g : Word G k).letters) :=
    append_mem_Ix_append (by simp [Ix_line]) (by simp [Ix_line])
  refine ⟨eqToHom (hom_eq_of_letters_eq rfl) ⊗ₜ[k] eqToHom (hom_eq_of_letters_eq rfl),
    tmul_ne_zero (fun h0 => ?_) fun h0 => ?_⟩
  · have h1 := congrArg (fun φ => Hom.toFun φ ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)])) h0
    erw [toFun_eqToHom_self _ hm] at h1
    exact one_ne_zero h1
  · have h1 := congrArg (fun φ => Hom.toFun φ ([(g, 0)] ++ [(g, 0)]) ([(g, 0)] ++ [(g, 0)])) h0
    erw [toFun_eqToHom_self _ hm] at h1
    exact one_ne_zero h1

variable [IsAlgClosed k] (h : (semistrict c).IsPrefusion k) (χ : AddChar G k)
  (hχ : ∀ g, χ g ^ 4 = 1)

/-- For the pivotal structure twisted by `χ` the line of `g` has the dimension `χ g ^ 2`. -/
theorem dim_short (g : G) : h.dim (pivotalT c χ hχ) (short c g).1 = χ g ^ 2 := by
  have hx : Ix (Word.letters (line g : Word G k)) = {[(g, 0)]} := Ix_line g
  refine (dimT_eq_sum c χ hχ h _).trans ?_
  refine (congrArg (fun s => ∑ x ∈ s, χ (-deg x) * χ (-deg x)) hx).trans ?_
  rw [Finset.sum_singleton, deg_singleton, char_neg_mul_char_neg_of_pow_four hχ, sq]

end Published2.DouglasReutter.LineLabel
