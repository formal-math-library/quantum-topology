/-
Lattices of colour vectors on classes of colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralLattice
import Canon.Lemmas.LinkPoly.FoamEvaluation.EdgeDots
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColourSpecialise
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegularAlongDiagonal

/-!
# Lattices that are cyclic on classes

Two colourings of a web are of one class for two pigments `a` and `b` when they differ only in
which of the two a segment carries.  On a class the functions that matter are the coordinates
`x_a - x_b` of the segments that carry `a`; over a ring `𝓐` of rational functions they generate an
algebra.  The lattice of colour vectors over `𝓐` is cyclic on the class when it lies in one of its
vectors times this algebra.

The ring has to hold the polynomials and enough inverses to tell the class from other colourings.
The functions regular along `x_a = x_b` will do, and for two pigments, where there is one class,
the polynomials themselves.

## Main definitions

* `FloerLinks.ClassCyclic.IsClassRing`: the rings, with
  `FloerLinks.ClassCyclic.regularRing`.
* `FloerLinks.ClassCyclic.colourSpan`, `FloerLinks.ClassCyclic.classOf`.
* `FloerLinks.ClassCyclic.classAlgebra`: the algebra of the coordinates.
* `FloerLinks.ClassCyclic.HasGeneratorOn`, `FloerLinks.ClassCyclic.IsClassCyclicOver`,
  `FloerLinks.ClassCyclic.IsClassCyclic`.
* `FloerLinks.ClassCyclic.CarriesSpan`: matrices that carry lattices.

## Main results

* `FloerLinks.ClassCyclic.exists_classSelection`: a diagonal that carries lattices, vanishes
  off a class and is a unit on it.
* `FloerLinks.ClassCyclic.inv_mem_classAlgebra`: units of the algebra.
* `FloerLinks.ClassCyclic.classAlgebra_congruent`: its values are congruent to each other.
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation MvPolynomial

noncomputable section

namespace FloerLinks.ClassCyclic

/-- The rings of rational functions that hold the polynomials. -/
abbrev FunctionRing (N : ℕ) : Type := Subalgebra (MvPolynomial (Fin N) ℤ) (RatFunInt N)

variable {N : ℕ} {Γ Δ : PlaneWeb} {a b : Fin N} {𝓐 : FunctionRing N}

/-- The ring holds the inverses of the polynomials that do not vanish at some unit vector off `a`
and `b`. -/
class IsClassRing (a b : Fin N) (𝓐 : FunctionRing N) : Prop where
  inv_mem {x : Fin N} (hxa : x ≠ a) (hxb : x ≠ b) {q : MvPolynomial (Fin N) ℤ}
    (hq : eval (fun i => if i = x then (1 : ℤ) else 0) q ≠ 0) :
    (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) q)⁻¹ ∈ 𝓐

/-- The ring of the functions regular along `x_a = x_b`. -/
def regularRing (a b : Fin N) : FunctionRing N where
  __ := regularAlong (R := ℤ) a b
  algebraMap_mem' := algebraMap_mem_regularAlong a b

instance (a b : Fin N) : IsClassRing a b (regularRing a b) where
  inv_mem {x} hxa hxb q hq := inv_algebraMap_mem_regularAlong fun hd => hq <| by
    have h := map_dvd (eval fun i => if i = x then (1 : ℤ) else 0) hd
    rwa [map_sub, eval_X, eval_X, if_neg (Ne.symm hxa), if_neg (Ne.symm hxb), sub_zero,
      zero_dvd_iff] at h

/-- The ring holds the integral powers of the differences of the other pairs of variables. -/
theorem zpow_diagonal_mem [IsClassRing a b 𝓐] {h l : Fin N} (hhl : h ≠ l)
    (hne : (h, l) ≠ (a, b)) (hne' : (h, l) ≠ (b, a)) (n : ℤ) : diagonal ℤ h l ^ n ∈ 𝓐 := by
  obtain ⟨v, hv, hva, hvb⟩ : ∃ v, (v = h ∨ v = l) ∧ v ≠ a ∧ v ≠ b := by
    by_cases h1 : h = a
    · exact ⟨l, Or.inr rfl, fun e => hhl (h1.trans e.symm), fun e => hne (by rw [h1, e])⟩
    · by_cases h2 : h = b
      · exact ⟨l, Or.inr rfl, fun e => hne' (by rw [h2, e]), fun e => hhl (h2.trans e.symm)⟩
      · exact ⟨h, Or.inl rfl, h1, h2⟩
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]
    exact pow_mem (𝓐.algebraMap_mem _) m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    refine pow_mem (IsClassRing.inv_mem hva hvb ?_) m
    rw [map_sub, eval_X, eval_X]
    rcases hv with rfl | rfl
    · simp [hhl.symm]
    · simp [hhl]

/-- The span of the colour vectors over the ring. -/
def colourSpan (𝓐 : FunctionRing N) (Γ : PlaneWeb) : Submodule 𝓐 (ColourFunction N Γ) :=
  Submodule.span _ (Set.range fun F => colourVector N (Γ := Γ) F)

/-- The two labellings differ at most in which of `a` and `b` a segment carries. -/
def SameClass (a b : Fin N) {n : ℕ} (γ γ' : Fin n → Finset (Fin N)) : Prop :=
  ∀ e, ∀ x, x ≠ a → x ≠ b → (x ∈ γ e ↔ x ∈ γ' e)

/-- The colourings of the class of a labelling. -/
def classOf (a b : Fin N) (γ₀ : Fin Γ.numEdges → Finset (Fin N)) :
    Set (Fin Γ.numEdges → Finset (Fin N)) :=
  {γ | Γ.IsColouring γ ∧ SameClass a b γ₀ γ}

/-- The coordinate of a segment: `x_a - x_b` where it carries `a`, and zero elsewhere. -/
def swapCoordinate (a b : Fin N) (S : Set (Fin Γ.numEdges → Finset (Fin N)))
    (e : Fin Γ.numEdges) (γ : S) : RatFunInt N :=
  if a ∈ γ.1 e then diagonal ℤ a b else 0

/-- The algebra that the coordinates generate over the ring. -/
def classAlgebra (𝓐 : FunctionRing N) (a b : Fin N)
    (S : Set (Fin Γ.numEdges → Finset (Fin N))) : Subalgebra 𝓐 (S → RatFunInt N) :=
  Algebra.adjoin _ (Set.range (swapCoordinate a b S))

/-- On the set the lattice lies in one of its vectors times the algebra of the coordinates. -/
def HasGeneratorOn (𝓐 : FunctionRing N) (a b : Fin N)
    (S : Set (Fin Γ.numEdges → Finset (Fin N))) : Prop :=
  ∃ ω ∈ colourSpan 𝓐 Γ, (∀ γ ∈ S, ω γ ≠ 0) ∧
    ∀ v ∈ colourSpan 𝓐 Γ, (fun γ : S => v γ / ω γ) ∈ classAlgebra 𝓐 a b S

/-- The lattice of the web over the rings `𝓡 a b` is cyclic on every class. -/
def IsClassCyclicOver (𝓡 : Fin N → Fin N → FunctionRing N) (Γ : PlaneWeb) : Prop :=
  ∀ a b : Fin N, a ≠ b → ∀ γ₀, Γ.IsColouring γ₀ →
    HasGeneratorOn (𝓡 a b) a b (classOf (Γ := Γ) a b γ₀)

/-- The lattice of the web over the functions regular along `x_a = x_b` is cyclic on every class
for `a` and `b`. -/
abbrev IsClassCyclic (N : ℕ) (Γ : PlaneWeb) : Prop := IsClassCyclicOver (N := N) regularRing Γ

/-- The matrix carries lattices over the ring. -/
def CarriesSpan (𝓐 : FunctionRing N) (M : Matrix (Fin Γ.numEdges → Finset (Fin N))
    (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N)) : Prop :=
  ∀ F : FoamBetween PlaneWeb.empty Γ, Matrix.vecMul (colourVector N F) M ∈ colourSpan 𝓐 Δ

section Lattice

/-- A colour vector lies in the lattice. -/
theorem colourVector_mem (F : FoamBetween PlaneWeb.empty Γ) :
    colourVector N F ∈ colourSpan 𝓐 Γ :=
  Submodule.subset_span ⟨F, rfl⟩

/-- A vector of the lattice over symmetric polynomials lies in the lattice over the ring. -/
theorem mem_colourSpan_of_mem_colourLattice {x : ColourFunction N Γ} (hx : x ∈ colourLattice N Γ) :
    x ∈ colourSpan 𝓐 Γ := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    convert Submodule.smul_mem _
      (⟨algebraMap (SymPoly N ℤ) (RatFunInt N) a, 𝓐.algebraMap_mem a.1⟩ : 𝓐) hx using 1
    funext γ
    simp [Algebra.smul_def]

/-- A vector of the lattice vanishes off the colourings. -/
theorem eq_zero_of_mem {x : ColourFunction N Γ} (hx : x ∈ colourSpan 𝓐 Γ)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : ¬ Γ.IsColouring γ) : x γ = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    exact colourVector_eq_zero F fun h => hγ h.isColouring
  | zero => rfl
  | add x y _ _ hx hy => rw [Pi.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [Pi.smul_apply, hx, smul_zero]

/-- A matrix that carries lattices carries every vector of them. -/
theorem CarriesSpan.vecMul_mem {M : Matrix (Fin Γ.numEdges → Finset (Fin N))
    (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N)} (hM : CarriesSpan 𝓐 M)
    {x : ColourFunction N Γ} (hx : x ∈ colourSpan 𝓐 Γ) :
    Matrix.vecMul x M ∈ colourSpan 𝓐 Δ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    exact hM F
  | zero => rw [Matrix.zero_vecMul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_vecMul]; exact add_mem hx hy
  | smul c x _ hx => rw [Matrix.smul_vecMul]; exact Submodule.smul_mem _ c hx

/-- Products carry lattices. -/
theorem CarriesSpan.mul {Θ : PlaneWeb} {M : Matrix (Fin Γ.numEdges → Finset (Fin N))
    (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N)}
    {M' : Matrix (Fin Δ.numEdges → Finset (Fin N))
      (Fin Θ.numEdges → Finset (Fin N)) (RatFunInt N)}
    (hM : CarriesSpan 𝓐 M) (hM' : CarriesSpan 𝓐 M') : CarriesSpan 𝓐 (M * M') :=
  fun F => by
    rw [← Matrix.vecMul_vecMul]
    exact hM'.vecMul_mem (hM F)

/-- Combinations with coefficients in the ring carry lattices. -/
theorem CarriesSpan.sub_smul {M M' : Matrix (Fin Γ.numEdges → Finset (Fin N))
    (Fin Δ.numEdges → Finset (Fin N)) (RatFunInt N)}
    (hM : CarriesSpan 𝓐 M) (hM' : CarriesSpan 𝓐 M') {c : RatFunInt N}
    (hc : c ∈ 𝓐) : CarriesSpan 𝓐 (M - c • M') := fun F => by
  rw [Matrix.vecMul_sub, Matrix.vecMul_smul]
  exact sub_mem (hM F) (Submodule.smul_mem _ (⟨c, hc⟩ : 𝓐) (hM' F))

/-- The colour matrix of a foam carries lattices. -/
theorem carriesSpan_colourMatrix (W : FoamBetween Γ Δ) :
    CarriesSpan 𝓐 (colourMatrix N W) := fun F => by
  rw [← colourVector_stack]
  exact colourVector_mem _

/-- The identity carries lattices. -/
theorem carriesSpan_one : CarriesSpan (Γ := Γ) (Δ := Γ) 𝓐 1 := fun F => by
  rw [Matrix.vecMul_one]
  exact colourVector_mem F

/-- The diagonal of the sum of the variables at a segment less a polynomial carries lattices. -/
theorem carriesSpan_diagonal_sub (e : Fin Γ.numEdges) (r : MvPolynomial (Fin N) ℤ) :
    CarriesSpan 𝓐 (Matrix.diagonal fun γ : Fin Γ.numEdges → Finset (Fin N) =>
      algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (∑ i ∈ γ e, X i - r)) := fun F => by
  have hX : algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) r ∈
      𝓐 := 𝓐.algebraMap_mem _
  have h : (Matrix.vecMul (colourVector N F) (Matrix.diagonal fun γ : Fin Γ.numEdges →
      Finset (Fin N) => algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)
        (∑ i ∈ γ e, X i - r))) = colourVector N (F.withTopDot e) -
      (⟨_, hX⟩ : 𝓐) • colourVector N F := by
    funext γ
    rw [Matrix.vecMul_diagonal, Pi.sub_apply, Pi.smul_apply, F.colourVector_withTopDot,
      Subalgebra.smul_def, smul_eq_mul, map_sub]
    ring
  rw [h]
  exact sub_mem (colourVector_mem _) (Submodule.smul_mem _ _ (colourVector_mem _))

/-- **Selection.**  A diagonal carries lattices, vanishes at the colourings off a class and has
values with regular inverses on it. -/
theorem exists_classSelection [IsClassRing a b 𝓐] (γ₀ : Fin Γ.numEdges → Finset (Fin N)) :
    ∃ g : ColourFunction N Γ, CarriesSpan 𝓐 (Matrix.diagonal g) ∧
      (∀ γ, Γ.IsColouring γ → γ ∉ classOf a b γ₀ → g γ = 0) ∧
      ∀ γ ∈ classOf a b γ₀, g γ ≠ 0 ∧ (g γ)⁻¹ ∈ 𝓐 := by
  classical
  suffices h : ∀ s : Finset (Fin Γ.numEdges → Finset (Fin N)),
      ∃ g : ColourFunction N Γ, CarriesSpan 𝓐 (Matrix.diagonal g) ∧
        (∀ γ ∈ s, ¬ SameClass a b γ₀ γ → g γ = 0) ∧
        ∀ γ ∈ classOf a b γ₀, g γ ≠ 0 ∧ (g γ)⁻¹ ∈ 𝓐 by
    obtain ⟨g, hg, h0, h1⟩ := h Finset.univ
    exact ⟨g, hg, fun γ hγ hn => h0 γ (Finset.mem_univ γ) fun hs => hn ⟨hγ, hs⟩, h1⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun _ => 1, by simpa only [Matrix.diagonal_one] using carriesSpan_one,
      by simp, fun _ _ => ⟨one_ne_zero, by simp [one_mem]⟩⟩
  | insert δ s _ ih =>
    obtain ⟨g, hg, h0, h1⟩ := ih
    by_cases hs : SameClass a b γ₀ δ
    · refine ⟨g, hg, fun γ hγ hn => ?_, h1⟩
      rcases Finset.mem_insert.1 hγ with rfl | hγ
      exacts [absurd hs hn, h0 γ hγ hn]
    simp only [SameClass, not_forall] at hs
    obtain ⟨e, x, hxa, hxb, hne⟩ := hs
    let q : (Fin Γ.numEdges → Finset (Fin N)) → MvPolynomial (Fin N) ℤ :=
      fun γ => ∑ i ∈ γ e, X i - ∑ i ∈ δ e, X i
    refine ⟨fun γ => algebraMap _ (RatFunInt N) (q γ) * g γ, ?_, fun γ hγ hn => ?_,
      fun γ hγ => ?_⟩
    · rw [← Matrix.diagonal_mul_diagonal]
      exact (carriesSpan_diagonal_sub e _).mul hg
    · rcases Finset.mem_insert.1 hγ with rfl | hγ
      · simp [q]
      · simp [h0 γ hγ hn]
    · have hq : eval (fun i => if i = x then (1 : ℤ) else 0) (q γ) ≠ 0 := fun h' => by
        simp only [q, map_sub, map_sum, eval_X, Finset.sum_ite_eq', ← hγ.2 e x hxa hxb] at h'
        rw [sub_eq_zero] at h'
        split_ifs at h' <;> tauto
      obtain ⟨hg0, hgr⟩ := h1 γ hγ
      refine ⟨mul_ne_zero (fun h0' => hq ?_) hg0, ?_⟩
      · rw [(map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) ℤ)
          (RatFunInt N))).1 h0', map_zero]
      · rw [mul_inv]
        exact mul_mem (IsClassRing.inv_mem hxa hxb hq) hgr

end Lattice

section Algebra

variable {S : Set (Fin Γ.numEdges → Finset (Fin N))}

/-- A regular constant lies in the algebra. -/
theorem const_mem_classAlgebra {c : RatFunInt N} (hc : c ∈ 𝓐) :
    (fun _ : S => c) ∈ classAlgebra 𝓐 a b S :=
  (classAlgebra 𝓐 a b S).algebraMap_mem (⟨c, hc⟩ : 𝓐)

/-- The inverse of a function of the algebra with regular inverse values is in the algebra. -/
theorem inv_mem_classAlgebra {f : S → RatFunInt N} (hf : f ∈ classAlgebra 𝓐 a b S)
    (hne : ∀ γ, f γ ≠ 0) (hinv : ∀ γ, (f γ)⁻¹ ∈ 𝓐) :
    (fun γ => (f γ)⁻¹) ∈ classAlgebra 𝓐 a b S := by
  classical
  have : Fintype S := Fintype.ofFinite _
  suffices h : ∀ s : Finset S, ∃ g ∈ classAlgebra 𝓐 a b S, ∀ γ ∈ s, g γ = (f γ)⁻¹ by
    obtain ⟨g, hg, h⟩ := h Finset.univ
    rwa [show (fun γ => (f γ)⁻¹) = g from funext fun γ => (h γ (Finset.mem_univ γ)).symm]
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | insert δ s _ ih =>
    obtain ⟨g, hg, h⟩ := ih
    refine ⟨g + (1 - f * g) * fun _ => (f δ)⁻¹,
      add_mem hg (mul_mem (sub_mem (one_mem _) (mul_mem hf hg))
        (const_mem_classAlgebra (hinv δ))), fun γ hγ => ?_⟩
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · field_simp [hne γ]
      ring
    · rw [h γ hγ]
      field_simp [hne γ]
      ring

/-- The values of a function of the algebra are regular and congruent to each other modulo
`x_a - x_b`. -/
theorem classAlgebra_congruent (hab : a ≠ b) {f : S → RatFunInt N}
    (hf : f ∈ classAlgebra 𝓐 a b S) (γ γ' : S) :
    f γ ∈ 𝓐 ∧
      (f γ - f γ') * (diagonal ℤ a b)⁻¹ ∈ 𝓐 := by
  induction hf using Algebra.adjoin_induction generalizing γ γ' with
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    have hd := diagonal_ne_zero (R := ℤ) hab
    have hx : diagonal ℤ a b ∈ 𝓐 := 𝓐.algebraMap_mem _
    unfold swapCoordinate
    constructor <;> split_ifs <;>
      simp [mul_inv_cancel₀ hd, hx, zero_mem, one_mem]
  | algebraMap c =>
    refine ⟨c.2, ?_⟩
    show (c.1 - c.1) * _ ∈ 𝓐
    simp [zero_mem]
  | add f g _ _ hf hg =>
    refine ⟨add_mem (hf γ γ').1 (hg γ γ').1, ?_⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
    exact add_mem (hf γ γ').2 (hg γ γ').2
  | mul f g _ _ hf hg =>
    refine ⟨mul_mem (hf γ γ').1 (hg γ γ').1, ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, show (f γ * g γ - f γ' * g γ') * (diagonal ℤ a b)⁻¹ =
      (f γ - f γ') * (diagonal ℤ a b)⁻¹ * g γ + f γ' * ((g γ - g γ') * (diagonal ℤ a b)⁻¹) by
        ring]
    exact add_mem (mul_mem (hf γ γ').2 (hg γ γ').1) (mul_mem (hf γ' γ').1 (hg γ γ').2)

end Algebra

end FloerLinks.ClassCyclic
