/-
Lemmas only: the signed discs pass through the triangles of each label.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.ExponentLevels

/-!
# The Leibniz rule of one label

Where the signed ends of triangles add up to zero over each class and the discs at three corners
have label zero, the counts of the discs pass through the counts of the triangles of each label
up to the sign of the middle vertex, in every multiplicity (Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Theorem 8.12, with signs and labels).

## Main results

* `FloerTheory.SignedRectangles.leibniz_of_configurations`: the rule for counts.
* `FloerTheory.SignedRectangles.convolve_discs_labelledLevels`: the rule of one label.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.FlavourLevels (convolve)
open FloerAnalysis.Degeneration (Gen Disc exponent)
open FloerAnalysis.Weighted (Triangle triangleExponent)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R]

/-- **Signed ends give the Leibniz rule** of the counts in each multiplicity. -/
theorem leibniz_of_configurations {A B C K : Type*} [Finite A] [Finite B] [Finite C]
    {DA : A → A → Type*} {DB : B → B → Type*} {DC : C → C → Type*} {N : A → B → C → Type*}
    {MA : ∀ x x', DA x x' → ℤ → Prop} {MB : ∀ y y', DB y y' → ℤ → Prop}
    {MC : ∀ v v', DC v v' → ℤ → Prop} {MN : ∀ x y v, N x y v → ℤ → Prop}
    {σA : ∀ x x', DA x x' → R} {σB : ∀ y y', DB y y' → R} {σC : ∀ v v', DC v v' → R}
    {σN : ∀ x y v, N x y v → R} {κ : A → R} {x : A} {y : B} {v : C}
    {glue : ((Σ x', DA x x' × N x' y v) ⊕ (Σ y', DB y y' × N x y' v)) ⊕
      (Σ v', N x y v' × DC v' v) → K} {MK : K → ℤ → Prop} (n : ℤ)
    (h₁ : ∀ x', IsLevelledPair (MA x x') (MN x' y v)
      fun e m => MK (glue (.inl (.inl ⟨x', e⟩))) m)
    (h₂ : ∀ y', IsLevelledPair (MB y y') (MN x y' v)
      fun e m => MK (glue (.inl (.inr ⟨y', e⟩))) m)
    (h₃ : ∀ v', IsLevelledPair (MN x y v') (MC v' v) fun e m => MK (glue (.inr ⟨v', e⟩)) m)
    (hsum : ∀ k, MK k n → Finite {t // glue t = k} →
      ∑ᶠ t : {t // glue t = k}, FarFloer.Signs.configurationSign σA σB σC σN κ x y v t.1 = 0) :
    convolve (fun p q => levelCount (σA p q) (MA p q))
        (fun p q => levelCount (σN p y q) (MN p y q)) x v n +
      κ x * convolve (fun p q => levelCount (σB p q) (MB p q))
        (fun p q => levelCount (σN x p q) (MN x p q)) y v n =
      convolve (fun p q => levelCount (σN p y q) (MN p y q))
        (fun p q => levelCount (σC p q) (MC p q)) x v n := by
  have key := convolve_derived_leibniz n h₁ h₂ h₃ hsum (fun _ => (1 : R))
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ => 1)
    (fun _ => (zero_add 1).symm) (fun _ => (zero_add 1).symm) fun _ => (add_zero 1).symm
  simpa [convolve, zero_mul, one_mul, levelCount] using key

variable {l : ℕ} {M : Type*} [AddCommMonoid M] {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {d : ℕ} {α β γ : Fin d → Circle → S} {w : Fin l → S} {i₀ : Fin l}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **The discs pass through the triangles of each label** where the discs at the corners have
label zero. -/
theorem convolve_discs_labelledLevels
    (hoff : ∀ i k, w i ∉ range (α k) ∧ w i ∉ range (β k) ∧ w i ∉ range (γ k))
    [Finite (Gen α β)] [Finite (Gen β γ)] [Finite (Gen α γ)]
    (hab : DiscLevelled α β w i₀ Jab) (hbc : DiscLevelled β γ w i₀ Jbc)
    (hac : DiscLevelled α γ w i₀ Jac) (hK : TriangleLevelled α β γ w i₀ K)
    {sA : ∀ x x', Disc α β Jab x x' → R} {sB : ∀ y y', Disc β γ Jbc y y' → R}
    {sC : ∀ v v', Disc α γ Jac v v' → R} {sN : ∀ x y v, Triangle α β γ K x y v → R}
    {κ : Gen α β → R} {x : Gen α β} {y : Gen β γ} {v : Gen α γ} (n : ℤ)
    (hsum : ∀ ψ, Finite {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K
        x y v t = ψ} →
      ∑ᶠ t : {t // MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K
        x y v t = ψ}, FarFloer.Signs.configurationSign sA sB sC sN κ x y v t.1 = 0)
    (m : Fin l → M)
    (lA : ∀ x' (t : Disc α β Jab x x'), ∑ k, exponent α β w t.1.1 k • m k = 0)
    (lB : ∀ y' (t : Disc β γ Jbc y y'), ∑ k, exponent β γ w t.1.1 k • m k = 0)
    (lC : ∀ v' (t : Disc α γ Jac v' v), ∑ k, exponent α γ w t.1.1 k • m k = 0) (e : M) :
    convolve (fun p q => levelCount (sA p q) fun t r =>
        IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r)
        (fun p q k => (labelledLevels α β γ w i₀ sN m p y q k).coeff e) x v n +
      κ x * convolve (fun p q => levelCount (sB p q) fun t r =>
        IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i₀) t.1.1 r)
        (fun p q k => (labelledLevels α β γ w i₀ sN m x p q k).coeff e) y v n =
      convolve (fun p q k => (labelledLevels α β γ w i₀ sN m p y q k).coeff e)
        (fun p q => levelCount (sC p q) fun t r =>
          IsClassMultiplicity (range ∘ α) (range ∘ γ) (w i₀) t.1.1 r) x v n := by
  classical
  have ha : ∀ i k, w i ∉ (range ∘ α) k := fun i k => (hoff i k).1
  have hb : ∀ i k, w i ∉ (range ∘ β) k := fun i k => (hoff i k).2.1
  have hc : ∀ i k, w i ∉ (range ∘ γ) k := fun i k => (hoff i k).2.2
  have hu : ∀ {x y v} (i : Fin l) (ψ : TriangleClass (torus (range ∘ α)) (torus (range ∘ β))
      (torus (range ∘ γ)) (x : Gen α β).1 (y : Gen β γ).1 (v : Gen α γ).1),
      ∃! r, IsTriangleMultiplicity (w i) ψ r :=
    fun i ψ => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) ψ
  let lab := fun p q r (t : Triangle α β γ K p q r) =>
    ∑ k, triangleExponent α β γ w t.1.1 k • m k
  -- the triangles of the label alone
  let sN' := fun p q r (t : Triangle α β γ K p q r) => if lab p q r t = e then sN p q r t else 0
  have hcount : ∀ p q r k, levelCount (sN' p q r) (fun t j => IsTriangleMultiplicity (w i₀) t.1.1 j)
      k = (labelledLevels α β γ w i₀ sN m p q r k).coeff e := fun p q r k => by
    have := (hK p q r).finite k
    refine Eq.trans (finsum_congr fun t => ?_)
      ((((Finsupp.applyAddHom e).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)).map_finsum
        (Set.toFinite _)).symm
    simp [sN', lab, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [← hcount]
  have e₁ : ∀ (x' : Gen α β) (t : Disc α β Jab x x') (u : Triangle α β γ K x' y v),
      ∑ k, triangleExponent α β γ w (spliceFirst t.1.1 u.1.1) k • m k = lab x' y v u :=
    fun x' t u => (sum_smul_add ((hab x x').exponentOf_glue (hK x' y v) t u
      (S := fun i => IsTriangleMultiplicity (w i) (spliceFirst t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceFirst (ha i) (hb i) (hc i) hn hm) m).trans
        ((congrArg (· + _) (lA x' t)).trans (zero_add _))
  have e₂ : ∀ (y' : Gen β γ) (t : Disc β γ Jbc y y') (u : Triangle α β γ K x y' v),
      ∑ k, triangleExponent α β γ w (spliceSecond t.1.1 u.1.1) k • m k = lab x y' v u :=
    fun y' t u => (sum_smul_add ((hbc y y').exponentOf_glue (hK x y' v) t u
      (S := fun i => IsTriangleMultiplicity (w i) (spliceSecond t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceSecond (ha i) (hb i) (hc i) hn hm) m).trans
        ((congrArg (· + _) (lB y' t)).trans (zero_add _))
  have e₃ : ∀ (v' : Gen α γ) (t : Triangle α β γ K x y v') (u : Disc α γ Jac v' v),
      ∑ k, triangleExponent α β γ w (spliceThird t.1.1 u.1.1) k • m k = lab x y v' t :=
    fun v' t u => (sum_smul_add ((hK x y v').exponentOf_glue (hac v' v) t u
      (S := fun i => IsTriangleMultiplicity (w i) (spliceThird t.1.1 u.1.1)) (fun i => hu i _)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceThird (ha i) (hb i) (hc i) hn hm) m).trans
        ((congrArg (_ + ·) (lC v' u)).trans (add_zero _))
  exact leibniz_of_configurations (DA := Disc α β Jab) (DB := Disc β γ Jbc) (DC := Disc α γ Jac)
    (N := Triangle α β γ K)
    (MA := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ β) (w i₀) t.1.1 r)
    (MB := fun _ _ t r => IsClassMultiplicity (range ∘ β) (range ∘ γ) (w i₀) t.1.1 r)
    (MC := fun _ _ t r => IsClassMultiplicity (range ∘ α) (range ∘ γ) (w i₀) t.1.1 r)
    (MN := fun _ _ _ t r => IsTriangleMultiplicity (w i₀) t.1.1 r)
    (σA := sA) (σB := sB) (σC := sC) (σN := sN') (κ := κ)
    (glue := MinusTriangle.glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x y v)
    (MK := fun ψ r => IsTriangleMultiplicity (w i₀) ψ r) n
    (fun x' => (hab x x').isLevelledPair (hK x' y v) (fun _ => hu i₀ _)
      fun _ _ _ _ hn hm => isTriangleMultiplicity_spliceFirst (ha i₀) (hb i₀) (hc i₀) hn hm)
    (fun y' => (hbc y y').isLevelledPair (hK x y' v) (fun _ => hu i₀ _)
      fun _ _ _ _ hn hm => isTriangleMultiplicity_spliceSecond (ha i₀) (hb i₀) (hc i₀) hn hm)
    (fun v' => (hK x y v').isLevelledPair (hac v' v) (fun _ => hu i₀ _)
      fun _ _ _ _ hn hm => isTriangleMultiplicity_spliceThird (ha i₀) (hb i₀) (hc i₀) hn hm)
    fun ψ _ hfin => finsum_fibre_weighted_eq_zero
      (W := fun ψ => if ∑ k, triangleExponent α β γ w ψ k • m k = e then 1 else 0)
      (σ := FarFloer.Signs.configurationSign sA sB sC sN κ x y v)
      (fun t => by
        rcases t with (⟨x', t, u⟩ | ⟨y', t, u⟩) | ⟨v', t, u⟩
        · show sA x x' t * sN' x' y v u =
            (if ∑ k, triangleExponent α β γ w (spliceFirst t.1.1 u.1.1) k • m k = e then 1 else 0) *
              (sA x x' t * sN x' y v u)
          rw [e₁]
          simp [sN']
        · show κ x * (sB y y' t * sN' x y' v u) =
            (if ∑ k, triangleExponent α β γ w (spliceSecond t.1.1 u.1.1) k • m k = e then 1
              else 0) *
              (κ x * (sB y y' t * sN x y' v u))
          rw [e₂]
          simp [sN']
        · show -(sN' x y v' t * sC v' v u) =
            (if ∑ k, triangleExponent α β γ w (spliceThird t.1.1 u.1.1) k • m k = e then 1 else 0) *
              -(sN x y v' t * sC v' v u)
          rw [e₃]
          simp [sN']) ψ (hsum ψ hfin)

end FloerTheory.SignedRectangles

end
