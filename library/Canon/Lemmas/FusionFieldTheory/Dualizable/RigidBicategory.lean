/-
A criterion for adjoints in a bicategory with semisimple categories of morphisms.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.SimpleBasis
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-!
# Adjoints in semisimple bicategories

Let finitely many objects of a bicategory have semisimple linear categories of 1-morphisms
between them, whiskering being additive.  Let `f` and `g` be opposite 1-morphisms such that
composition with `f` has universal arrows at the composites with `g`.  If every simple
1-morphism into the target of `f` composed with some 1-morphism receives a nonzero map from the
identity, then `f` is left adjoint to `g`, whatever the associator is.

The comparison of `h ≫ g` with itself that the counit induces is the identity at the identity, and
the pentagon bounds its kernels along left composition from below.  The bound is an equality
because the sum over all pairs of simple 1-morphisms of the traces of both sides agree; so the
kernels vanish.

## Main results

* `FusionFieldTheory.Dualizable.nonempty_adjunction_of_simpleBasis`
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

universe w w₂ v u

variable {k : Type w} [Field k] {B : Type u} [Bicategory.{w₂, v} B] {ι : Type}
  (p : ι → B) {i₀ j₀ : ι}

/-- Universal arrows for composition with a 1-morphism at the composites with another one. -/
structure CompUniversal (f : p i₀ ⟶ p j₀) (g : p j₀ ⟶ p i₀) where
  /-- The universal arrow. -/
  arrow : ∀ (l : ι) (h : p l ⟶ p j₀), (h ≫ g) ≫ f ⟶ h
  bijective : ∀ (l : ι) (h : p l ⟶ p j₀) (r : p l ⟶ p i₀),
    Function.Bijective fun φ : r ⟶ h ≫ g => φ ▷ f ≫ arrow l h

variable {p} {f : p i₀ ⟶ p j₀} {g : p j₀ ⟶ p i₀} (U : CompUniversal p f g)

namespace CompUniversal

/-- The counit that the universal arrow at the identity gives. -/
def counit : g ≫ f ⟶ 𝟙 (p j₀) :=
  (λ_ g).inv ▷ f ≫ U.arrow j₀ (𝟙 _)

/-- The arrow at a 1-morphism that the counit gives. -/
def counitAt {l : ι} (h : p l ⟶ p j₀) : (h ≫ g) ≫ f ⟶ h :=
  (α_ h g f).hom ≫ h ◁ U.counit ≫ (ρ_ h).hom

/-- The comparison of the arrow of the counit with the universal one. -/
noncomputable def comparison {l : ι} (h : p l ⟶ p j₀) : h ≫ g ⟶ h ≫ g :=
  ((U.bijective l h (h ≫ g)).2 (U.counitAt h)).choose

/-- The comparison carries the universal arrow to the arrow of the counit. -/
theorem comparison_spec {l : ι} (h : p l ⟶ p j₀) :
    U.comparison h ▷ f ≫ U.arrow l h = U.counitAt h :=
  ((U.bijective l h (h ≫ g)).2 (U.counitAt h)).choose_spec

/-- The arrows of the counit are natural. -/
theorem counitAt_naturality {l : ι} {h h' : p l ⟶ p j₀} (θ : h ⟶ h') :
    θ ▷ g ▷ f ≫ U.counitAt h' = U.counitAt h ≫ θ := by
  unfold counitAt
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

/-- The arrow of the counit at a composite. -/
theorem counitAt_comp {x y : ι} (a : p y ⟶ p x) (b : p x ⟶ p j₀) :
    U.counitAt (a ≫ b) =
      (α_ a b g).hom ▷ f ≫ (α_ a (b ≫ g) f).hom ≫ a ◁ U.counitAt b := by
  unfold counitAt
  bicategory

/-- The comparison at the identity is the identity. -/
theorem comparison_id : U.comparison (𝟙 (p j₀)) = 𝟙 _ := by
  apply (U.bijective j₀ (𝟙 _) _).1
  simp only
  rw [U.comparison_spec, id_whiskerRight, Category.id_comp]
  have : U.counitAt (𝟙 (p j₀)) = (λ_ g).hom ▷ f ≫ U.counit := by
    unfold counitAt
    bicategory
  rw [this, counit, hom_inv_whiskerRight_assoc]

/-- The comparison is natural up to the maps between the universal arrows. -/
theorem exists_comparison_naturality {l : ι} {h h' : p l ⟶ p j₀} (θ : h ⟶ h') :
    ∃ θ' : h ≫ g ⟶ h' ≫ g, θ ▷ g ≫ U.comparison h' = U.comparison h ≫ θ' := by
  obtain ⟨θ', hθ'⟩ := (U.bijective l h' (h ≫ g)).2 (U.arrow l h ≫ θ)
  refine ⟨θ', (U.bijective l h' (h ≫ g)).1 ?_⟩
  simp only at hθ' ⊢
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, U.comparison_spec,
    hθ', ← Category.assoc (U.comparison h ▷ f), U.comparison_spec]
  exact U.counitAt_naturality θ

variable [∀ i j, Preadditive (p i ⟶ p j)] [∀ i j, HasKernels (p i ⟶ p j)]
  [∀ i j l (a : p i ⟶ p j), (precomp (p l) a).Additive]
  [∀ i j l (f : p j ⟶ p l), (postcomp (p i) f).Additive]

/-- The kernels of the comparisons form a functor. -/
noncomputable def kernelFunctor (l : ι) : (p l ⟶ p j₀) ⥤ (p l ⟶ p i₀) where
  obj h := kernel (U.comparison h)
  map {h h'} θ := kernel.lift (U.comparison h') (kernel.ι (U.comparison h) ≫ θ ▷ g) (by
    obtain ⟨θ', e⟩ := U.exists_comparison_naturality θ
    rw [Category.assoc, e, kernel.condition_assoc, zero_comp])
  map_id h := equalizer.hom_ext (by simp)
  map_comp θ θ' := equalizer.hom_ext (by simp)

instance (l : ι) : (U.kernelFunctor l).Additive where
  map_add {h h'} {θ θ'} := by
    refine equalizer.hom_ext ?_
    refine (kernel.lift_ι _ _ _).trans (Eq.trans ?_ (Preadditive.add_comp _ _ _ _ _ _).symm)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (kernel.lift_ι _ _ _) (kernel.lift_ι _ _ _)).symm
    exact (congrArg (kernel.ι (U.comparison h) ≫ ·)
      ((postcomp (p l) g).map_add (f := θ) (g := θ'))).trans (Preadditive.comp_add _ _ _ _ _ _)

variable [∀ i j, Linear k (p i ⟶ p j)] (S : ∀ i j, SimpleBasis k (p i ⟶ p j))

/-- The sum over the pairs of one simple into `z` and one out of `z` of the traces of the kernels. -/
noncomputable def kernelTrace (z : ι) (t : (S z z).Index) : ℕ :=
  ∑ u, (S z i₀).mult u ((U.kernelFunctor z).obj ((S z z).obj t ≫ (S z i₀).obj u ≫ f))

/-- The trace of the kernels at composites, through the kernels of simples. -/
theorem kernelTrace_eq (z : ι) (t : (S z z).Index) :
    U.kernelTrace S z t = ∑ s, (S z j₀).mult s ((S z z).obj t ≫
      (U.kernelFunctor z).obj ((S z j₀).obj s) ≫ f) := by
  let F : (p z ⟶ p i₀) ⥤ (p z ⟶ p j₀) := postcomp (p z) f ⋙ precomp (p j₀) ((S z z).obj t)
  let K := U.kernelFunctor z
  calc U.kernelTrace S z t
      = ∑ u, ∑ s, (S z j₀).mult s (F.obj ((S z i₀).obj u)) *
          (S z i₀).mult u (K.obj ((S z j₀).obj s)) :=
        Finset.sum_congr rfl fun u _ =>
          (S z j₀).mult_map (S z i₀) K u (F.obj ((S z i₀).obj u))
    _ = ∑ s, ∑ u, (S z i₀).mult u (K.obj ((S z j₀).obj s)) *
          (S z j₀).mult s (F.obj ((S z i₀).obj u)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => Nat.mul_comm _ _
    _ = _ := Finset.sum_congr rfl fun s _ =>
        ((S z i₀).mult_map (S z j₀) F s (K.obj ((S z j₀).obj s))).symm

/-- The bound on kernels, summed, on the side of the composite. -/
theorem sum_kernel_comp {x y : ι} (a : (S y x).Index) (b : (S x y).Index) :
    ∑ u, ∑ s, (S y i₀).mult u ((U.kernelFunctor y).obj ((S y x).obj a ≫ (S x j₀).obj s)) *
        (S x j₀).mult s ((S x y).obj b ≫ (S y i₀).obj u ≫ f) =
      ∑ t, (S y y).mult t ((S y x).obj a ≫ (S x y).obj b) * U.kernelTrace S y t := by
  simp only [kernelTrace, Finset.mul_sum]
  rw [Finset.sum_comm (γ := (S y y).Index)]
  refine Finset.sum_congr rfl fun u _ => ?_
  let F : (p x ⟶ p j₀) ⥤ (p y ⟶ p i₀) := precomp (p j₀) ((S y x).obj a) ⋙ U.kernelFunctor y
  let F' : (p y ⟶ p y) ⥤ (p y ⟶ p i₀) :=
    postcomp (p y) ((S y i₀).obj u ≫ f) ⋙ U.kernelFunctor y
  calc _ = (S y i₀).mult u (F.obj ((S x y).obj b ≫ (S y i₀).obj u ≫ f)) := by
        rw [(S x j₀).mult_map (S y i₀) F]
        exact Finset.sum_congr rfl fun s _ => Nat.mul_comm _ _
    _ = (S y i₀).mult u (F'.obj ((S y x).obj a ≫ (S x y).obj b)) :=
        (S y i₀).mult_congr u ((U.kernelFunctor y).mapIso (α_ _ _ _).symm)
    _ = _ := (S y y).mult_map (S y i₀) F' u _

/-- The bound on kernels, summed, on the side of the composed kernel. -/
theorem sum_comp_kernel {x y : ι} (a : (S y x).Index) (b : (S x y).Index) :
    ∑ u, ∑ s, (S y i₀).mult u ((S y x).obj a ≫ (U.kernelFunctor x).obj ((S x j₀).obj s)) *
        (S x j₀).mult s ((S x y).obj b ≫ (S y i₀).obj u ≫ f) =
      ∑ t, (S x x).mult t ((S x y).obj b ≫ (S y x).obj a) * U.kernelTrace S x t := by
  simp only [U.kernelTrace_eq S, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (γ := (S x x).Index)]
  refine Finset.sum_congr rfl fun s _ => ?_
  let F : (p y ⟶ p i₀) ⥤ (p x ⟶ p j₀) := postcomp (p y) f ⋙ precomp (p j₀) ((S x y).obj b)
  let F' : (p x ⟶ p x) ⥤ (p x ⟶ p j₀) :=
    postcomp (p x) ((U.kernelFunctor x).obj ((S x j₀).obj s) ≫ f)
  calc _ = (S x j₀).mult s (F.obj ((S y x).obj a ≫ (U.kernelFunctor x).obj ((S x j₀).obj s))) :=
        ((S y i₀).mult_map (S x j₀) F s _).symm
    _ = (S x j₀).mult s (F'.obj ((S x y).obj b ≫ (S y x).obj a)) :=
        (S x j₀).mult_congr s (whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    _ = _ := (S x x).mult_map (S x j₀) F' s _

omit [∀ i j l (a : p i ⟶ p j), (precomp (p l) a).Additive]
  [∀ i j l (f : p j ⟶ p l), (postcomp (p i) f).Additive] in
include S in
/-- No simple object occurs in the kernel at the identity. -/
theorem mult_kernel_id (v : (S j₀ i₀).Index) :
    (S j₀ i₀).mult v ((U.kernelFunctor j₀).obj (𝟙 _)) = 0 := by
  refine Nat.eq_zero_of_not_pos fun h => ?_
  obtain ⟨φ, hφ⟩ := (S j₀ i₀).exists_ne_zero_of_mult_pos h
  refine hφ ((cancel_mono (kernel.ι (U.comparison (𝟙 (p j₀))))).mp ?_)
  have e : kernel.ι (U.comparison (𝟙 (p j₀))) = 0 :=
    (Category.comp_id _).symm.trans
      ((congrArg (kernel.ι _ ≫ ·) U.comparison_id.symm).trans (kernel.condition _))
  exact ((congrArg (φ ≫ ·) e).trans comp_zero).trans zero_comp.symm

variable [∀ i j, SplitMonoCategory (p i ⟶ p j)]

/-- Left composition of a kernel with a 1-morphism maps monomorphically to the kernel at the
composite. -/
theorem exists_mono_to_kernel {x y : ι} (a : p y ⟶ p x) (b : p x ⟶ p j₀) :
    ∃ m : a ≫ (U.kernelFunctor x).obj b ⟶ (U.kernelFunctor y).obj (a ≫ b), Mono m := by
  have hz : (a ◁ kernel.ι (U.comparison b) ≫ (α_ a b g).inv) ≫ U.comparison (a ≫ b) = 0 := by
    apply (U.bijective y (a ≫ b) _).1
    simp only
    rw [comp_whiskerRight, Category.assoc, U.comparison_spec, U.counitAt_comp, ← U.comparison_spec,
      comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc, whiskerLeft_comp,
      ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← whiskerLeft_comp,
      kernel.condition]
    have h₁ : a ◁ (0 : kernel (U.comparison b) ⟶ b ≫ g) = 0 :=
      (precomp (p i₀) a).map_zero _ _
    have h₂ : ∀ {r r' : p y ⟶ p i₀}, (0 : r ⟶ r') ▷ f = 0 := fun {r r'} =>
      (postcomp (p y) f).map_zero r r'
    rw [h₁, h₂, h₂, zero_comp, zero_comp]
  have : IsSplitMono (kernel.ι (U.comparison b)) := isSplitMono_of_mono _
  have : IsSplitMono (a ◁ kernel.ι (U.comparison b)) :=
    IsSplitMono.mk' ⟨a ◁ retraction (kernel.ι (U.comparison b)), by
      rw [← whiskerLeft_comp, IsSplitMono.id, whiskerLeft_id]⟩
  have hm : Mono (a ◁ kernel.ι (U.comparison b) ≫ (α_ a b g).inv) :=
    mono_comp' (IsSplitMono.mono _) inferInstance
  refine ⟨kernel.lift _ _ hz, ?_⟩
  exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hm (kernel.lift_ι (U.comparison (a ≫ b)) _ hz)

variable [Fintype ι]

include S in
/-- The bound on kernels along left composition is attained on every pair that left composition
and composition with `f` connect. -/
theorem mult_kernel_comp_mul_eq {x y : ι} (a : (S y x).Index) (b : (S x y).Index)
    (u : (S y i₀).Index) (s : (S x j₀).Index) :
    (S y i₀).mult u ((S y x).obj a ≫ (U.kernelFunctor x).obj ((S x j₀).obj s)) *
        (S x j₀).mult s ((S x y).obj b ≫ (S y i₀).obj u ≫ f) =
      (S y i₀).mult u ((U.kernelFunctor y).obj ((S y x).obj a ≫ (S x j₀).obj s)) *
        (S x j₀).mult s ((S x y).obj b ≫ (S y i₀).obj u ≫ f) := by
  let J := Σ (x : ι) (y : ι) (_ : (S y x).Index) (_ : (S x y).Index) (_ : (S y i₀).Index),
    (S x j₀).Index
  let lo : J → ℕ := fun ⟨x, y, a, b, u, s⟩ =>
    (S y i₀).mult u ((S y x).obj a ≫ (U.kernelFunctor x).obj ((S x j₀).obj s)) *
      (S x j₀).mult s ((S x y).obj b ≫ (S y i₀).obj u ≫ f)
  let hi : J → ℕ := fun ⟨x, y, a, b, u, s⟩ =>
    (S y i₀).mult u ((U.kernelFunctor y).obj ((S y x).obj a ≫ (S x j₀).obj s)) *
      (S x j₀).mult s ((S x y).obj b ≫ (S y i₀).obj u ≫ f)
  have le : ∀ z ∈ Finset.univ, lo z ≤ hi z := fun ⟨x, y, a, b, u, s⟩ _ => by
    obtain ⟨m, hm⟩ := U.exists_mono_to_kernel ((S y x).obj a) ((S x j₀).obj s)
    exact Nat.mul_le_mul_right _ ((S y i₀).mult_le_of_mono u m)
  have total : ∑ z, lo z = ∑ z, hi z := by
    simp only [J, Fintype.sum_sigma, lo, hi, U.sum_kernel_comp S, U.sum_comp_kernel S]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  exact (Finset.sum_eq_sum_iff_of_le le).mp total ⟨x, y, a, b, u, s⟩ (Finset.mem_univ _)

variable (hdual : ∀ (y : ι) (a : (S y j₀).Index), ∃ (b : p j₀ ⟶ p y)
  (φ : 𝟙 (p j₀) ⟶ b ≫ (S y j₀).obj a), φ ≠ 0)

include hdual in
/-- The kernels of the comparisons vanish at the simple 1-morphisms. -/
theorem mult_kernel_simple {y : ι} (a : (S y j₀).Index) (u : (S y i₀).Index) :
    (S y i₀).mult u ((U.kernelFunctor y).obj ((S y j₀).obj a)) = 0 := by
  classical
  refine Nat.eq_zero_of_not_pos fun hu => ?_
  let σ : (S j₀ j₀).Index → (p j₀ ⟶ p j₀) := (S j₀ j₀).obj
  let e : (S j₀ j₀).Index → ℕ := fun s => (S j₀ j₀).mult s (𝟙 _)
  let K := U.kernelFunctor
  let A := (S y j₀).obj a
  -- composition with the summands of the identity
  have right : ∀ {z} (h : p z ⟶ p j₀) (v : (S z j₀).Index),
      ∑ s, e s * (S z j₀).mult v (h ≫ σ s) = (S z j₀).mult v h := fun {z} h v =>
    (((S j₀ j₀).mult_map (S z j₀) (precomp (p j₀) h) v (𝟙 _)).symm.trans
      ((S z j₀).mult_congr v (ρ_ h)))
  have left : ∀ t v, ∑ s, e s * (S j₀ j₀).mult v (σ s ≫ σ t) = (S j₀ j₀).mult v (σ t) :=
    fun t v => (((S j₀ j₀).mult_map (S j₀ j₀) (postcomp (p j₀) (σ t)) v (𝟙 _)).symm.trans
      ((S j₀ j₀).mult_congr v (λ_ (σ t))))
  have orth : ∀ {s s'}, 0 < e s → 0 < e s' → s ≠ s' →
      ∀ v, (S j₀ j₀).mult v (σ s ≫ σ s') = 0 := by
    intro s s' hs hs' hne v
    by_contra hv
    rcases eq_or_ne v s with rfl | hvs
    · have h := left s' v
      rw [(S j₀ j₀).mult_of_ne hne, Finset.sum_eq_zero_iff] at h
      exact hv ((Nat.mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left hs.ne')
    · have h := right (σ s) v
      rw [(S j₀ j₀).mult_of_ne hvs, Finset.sum_eq_zero_iff] at h
      exact hv ((Nat.mul_eq_zero.mp (h s' (Finset.mem_univ _))).resolve_left hs'.ne')
  have hself : ∀ {s}, 0 < e s → 0 < (S j₀ j₀).mult s (σ s ≫ σ s) := by
    intro s hs
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := right (σ s) s
    rw [(S j₀ j₀).mult_self, Finset.sum_eq_single s (fun t _ hne => ?_) (by simp), h0,
      mul_zero] at h
    · exact zero_ne_one h
    · rcases Nat.eq_zero_or_pos (e t) with h' | h'
      · rw [h', zero_mul]
      · rw [orth hs h' (Ne.symm hne), mul_zero]
  -- a summand of the identity on which the kernel lives
  have hK : (S y i₀).mult u ((K y).obj A) =
      ∑ s, e s * (S y i₀).mult u ((K y).obj (A ≫ σ s)) :=
    ((S y i₀).mult_congr u ((K y).mapIso (ρ_ A).symm)).trans
      ((S j₀ j₀).mult_map (S y i₀) (precomp (p j₀) A ⋙ K y) u (𝟙 _))
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hK ▸ hu.ne')
  obtain ⟨hes, hus⟩ := Nat.mul_ne_zero_iff.mp hs
  have hA : ∀ v, v ≠ a → (S y j₀).mult v (A ≫ σ s) = 0 := fun v hv => by
    have h := right A v
    rw [(S y j₀).mult_of_ne hv, Finset.sum_eq_zero_iff] at h
    exact (Nat.mul_eq_zero.mp (h s (Finset.mem_univ _))).resolve_left hes
  have hAs : 0 < (S y j₀).mult a (A ≫ σ s) := by
    refine Nat.pos_of_ne_zero fun h0 => hus ?_
    rw [(S y j₀).mult_map (S y i₀) (K y)]
    refine Finset.sum_eq_zero fun v _ => ?_
    rcases eq_or_ne v a with rfl | hv
    · rw [h0, zero_mul]
    · rw [hA v hv, zero_mul]
  -- the kernel at the summand is zero
  have hKs : ∀ v, (S j₀ i₀).mult v ((K j₀).obj (σ s)) = 0 := fun v => by
    have h := ((S j₀ j₀).mult_map (S j₀ i₀) (K j₀) v (𝟙 _)).symm.trans (U.mult_kernel_id S v)
    rw [Finset.sum_eq_zero_iff] at h
    exact (Nat.mul_eq_zero.mp (h s (Finset.mem_univ _))).resolve_left hes
  have hzero : (S y i₀).mult u (A ≫ (K j₀).obj (σ s)) = 0 :=
    ((S j₀ i₀).mult_map (S y i₀) (precomp (p i₀) A) u _).trans
      (Finset.sum_eq_zero fun v _ => by rw [hKs v, zero_mul])
  have hW : ∀ b, (S j₀ j₀).mult s ((S j₀ y).obj b ≫ (S y i₀).obj u ≫ f) = 0 := fun b => by
    have h := U.mult_kernel_comp_mul_eq S a b u s
    rw [hzero, zero_mul] at h
    exact (Nat.mul_eq_zero.mp h.symm).resolve_left hus
  -- the simple occurs in the composite with `f`
  have huf : 0 < (S y j₀).mult a ((S y i₀).obj u ≫ f) := by
    obtain ⟨ψ, hψ⟩ := (S y i₀).exists_ne_zero_of_mult_pos hu
    refine (S y j₀).mult_pos_of_hom_to ((ψ ≫ kernel.ι _) ▷ f ≫ U.arrow y A) fun h => ?_
    have h₀ : ψ ≫ kernel.ι (U.comparison A) = 0 := by
      refine (U.bijective y A _).1 ?_
      simp only
      rw [h, show (0 : (S y i₀).obj u ⟶ A ≫ g) ▷ f = 0 from
        (postcomp (p y) f).map_zero _ _, zero_comp]
    exact hψ ((cancel_mono (kernel.ι (U.comparison A))).mp (h₀.trans zero_comp.symm))
  have hba : ∀ b : (S j₀ y).Index, (S j₀ j₀).mult s ((S j₀ y).obj b ≫ A) = 0 := fun b => by
    have h := ((S y j₀).mult_map (S j₀ j₀) (precomp (p j₀) ((S j₀ y).obj b)) s
      ((S y i₀).obj u ≫ f)).symm.trans (hW b)
    rw [Finset.sum_eq_zero_iff] at h
    exact (Nat.mul_eq_zero.mp (h a (Finset.mem_univ _))).resolve_left huf.ne'
  -- the dual puts that summand into a composite
  obtain ⟨b₀, φ, hφ⟩ := hdual y a
  obtain ⟨s', i, hi⟩ := (S j₀ j₀).exists_component_ne_zero φ hφ
  have hes' : 0 < e s' := (S j₀ j₀).mult_pos_of_ne_zero i fun h => hi (by rw [h, zero_comp])
  have hs' : 0 < (S j₀ j₀).mult s' (b₀ ≫ A) := (S j₀ j₀).mult_pos_of_ne_zero _ hi
  have hb₀ : (S j₀ j₀).mult s (b₀ ≫ A) = 0 :=
    ((S j₀ y).mult_map (S j₀ j₀) (postcomp (p j₀) A) s b₀).trans
      (Finset.sum_eq_zero fun b _ => by
        change _ * (S j₀ j₀).mult s ((S j₀ y).obj b ≫ A) = 0
        rw [hba b, mul_zero])
  have hne : s ≠ s' := by
    rintro rfl
    omega
  have hpos : 0 < (S j₀ j₀).mult s' ((b₀ ≫ A) ≫ σ s) := by
    refine ((S j₀ j₀).mult_congr s' (α_ b₀ A (σ s))).symm ▸ ?_
    refine lt_of_lt_of_le ?_ (le_of_eq
      ((S y j₀).mult_map (S j₀ j₀) (precomp (p j₀) b₀) s' (A ≫ σ s)).symm)
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ _, Nat.mul_pos hAs hs'⟩
  have hpos' : 0 < (S j₀ j₀).mult s' (((b₀ ≫ A) ≫ σ s) ≫ σ s') := by
    refine lt_of_lt_of_le ?_ (le_of_eq
      ((S j₀ j₀).mult_map (S j₀ j₀) (postcomp (p j₀) (σ s')) s' _).symm)
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨s', Finset.mem_univ _, Nat.mul_pos hpos (hself hes')⟩
  refine hpos'.ne' ?_
  rw [(S j₀ j₀).mult_congr s' (α_ (b₀ ≫ A) (σ s) (σ s'))]
  refine ((S j₀ j₀).mult_map (S j₀ j₀) (precomp (p j₀) (b₀ ≫ A)) s' _).trans ?_
  exact Finset.sum_eq_zero fun v _ => by
    rw [orth (Nat.pos_of_ne_zero hes) hes' hne v, zero_mul]

include S hdual in
/-- The comparisons are isomorphisms. -/
theorem isIso_comparison {l : ι} (h : p l ⟶ p j₀) : IsIso (U.comparison h) := by
  have hz : 𝟙 ((U.kernelFunctor l).obj h) = 0 :=
    (S l i₀).id_eq_zero_of_mult_eq_zero fun u => by
      rw [(S l j₀).mult_map (S l i₀)]
      exact Finset.sum_eq_zero fun a _ => by rw [U.mult_kernel_simple S hdual a u, mul_zero]
  have : Mono (U.comparison h) := by
    refine Preadditive.mono_of_kernel_zero (X := h ≫ g) ?_
    rw [← Category.id_comp (kernel.ι (U.comparison h))]
    exact (congrArg (· ≫ kernel.ι (U.comparison h)) hz).trans zero_comp
  have := (S l i₀).hom_finite (h ≫ g) (h ≫ g)
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
    (f := Linear.rightComp k (h ≫ g) (U.comparison h))).1
      (fun a b hab => (cancel_mono (U.comparison h)).mp hab) (𝟙 _)
  have hv : v ≫ U.comparison h = 𝟙 _ := hv
  exact ⟨v, by rw [← cancel_mono (U.comparison h), Category.assoc, hv, Category.comp_id,
    Category.id_comp], hv⟩

end CompUniversal

variable [∀ i j, Preadditive (p i ⟶ p j)] [∀ i j, Linear k (p i ⟶ p j)]
  [∀ i j, HasKernels (p i ⟶ p j)] [∀ i j, SplitMonoCategory (p i ⟶ p j)]
  [∀ i j l (a : p i ⟶ p j), (precomp (p l) a).Additive]
  [∀ i j l (f : p j ⟶ p l), (postcomp (p i) f).Additive] [Fintype ι]

include U in
/-- **Adjoints in semisimple bicategories.**  A 1-morphism with universal arrows for composition
with it at the composites with `g` is left adjoint to `g`, when every simple 1-morphism into its
target has a composite that receives a nonzero map from the identity. -/
theorem nonempty_adjunction_of_simpleBasis (S : ∀ i j, SimpleBasis k (p i ⟶ p j))
    (hdual : ∀ (y : ι) (a : (S y j₀).Index), ∃ (b : p j₀ ⟶ p y)
      (φ : 𝟙 (p j₀) ⟶ b ≫ (S y j₀).obj a), φ ≠ 0) :
    Nonempty (Bicategory.Adjunction f g) := by
  have := U.isIso_comparison S hdual f
  obtain ⟨φ, hφ⟩ := (U.bijective i₀ f (𝟙 _)).2 (λ_ f).hom
  simp only at hφ
  let η : 𝟙 (p i₀) ⟶ f ≫ g := φ ≫ inv (U.comparison f)
  have hη : η ▷ f ≫ U.counitAt f = (λ_ f).hom := by
    rw [← U.comparison_spec, ← comp_whiskerRight_assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, hφ]
  have hl : leftZigzag η U.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
    rw [← hη]
    unfold CompUniversal.counitAt leftZigzag
    bicategory
  have hr : ((ρ_ g).inv ≫ rightZigzag η U.counit ≫ (λ_ g).hom) ▷ f ≫ U.counit =
      (𝟙 g) ▷ f ≫ U.counit := by
    calc _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ (U.counit ▷ (g ≫ f) ≫ 𝟙 (p j₀) ◁ U.counit) ⊗≫ 𝟙 _ := by
          dsimp only [rightZigzag]; bicategory
      _ = 𝟙 _ ⊗≫ g ◁ leftZigzag η U.counit ⊗≫ U.counit ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange, leftZigzag]; bicategory
      _ = _ := by
          rw [hl]; bicategory
  refine ⟨{ unit := η, counit := U.counit, left_triangle := hl, right_triangle := ?_ }⟩
  have hinj : ((ρ_ g).inv ≫ rightZigzag η U.counit ≫ (λ_ g).hom) ≫ (λ_ g).inv =
      𝟙 g ≫ (λ_ g).inv := by
    apply (U.bijective j₀ (𝟙 _) g).1
    simp only
    rw [comp_whiskerRight, Category.assoc, comp_whiskerRight (𝟙 g), Category.assoc]
    exact hr
  rw [cancel_mono] at hinj
  rw [← cancel_epi (ρ_ g).inv, ← cancel_mono (λ_ g).hom, Category.assoc, hinj]
  simp

end FusionFieldTheory.Dualizable
