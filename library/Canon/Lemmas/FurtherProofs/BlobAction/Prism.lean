/-
Comparable monotone maps induce homotopic maps of homotopy colimits.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.HomotopyColimit

/-!
# Comparable maps of homotopy colimits

Let `f ≤ f'` be monotone maps of preorders, with natural maps of functors over them that are
compatible with the relations `f p ≤ f' p`.  Then the induced maps of homotopy colimits are
homotopic.

## Main results

* `FurtherProofs.BlobAction.CoefficientsHom.homotopy_of_le`.
* `FurtherProofs.BlobAction.CoefficientsHom.homotopy_comp_of_le`,
  `FurtherProofs.BlobAction.CoefficientsHom.hocolim_comp_congr`: comparable and equal composites.
-/

open CategoryTheory

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction.CoefficientsHom

variable {k : Type u} [CommRing k] {P P' : Type v} [Preorder P] [Preorder P']
  {F : Coefficients.{u, v, w} k P} {F' : Coefficients.{u, v, w} k P'} {S : Set P} {S' : Set P'}
  {f f' : P →o P'} (φ : CoefficientsHom F F' f) (φ' : CoefficientsHom F F' f')
  (hf : ∀ q ∈ S, f q ∈ S') (hf' : ∀ q ∈ S, f' q ∈ S') (h : ∀ p, f p ≤ f' p)

/-- The part of the prism operator in which the largest element comes from a smaller one. -/
def prismTail : ∀ (n : ℕ) (p : P), F.chains S n p →ₗ[k] F'.chains S' (n + 1) (f' p)
  | 0, _ => 0
  | n + 1, _ => F.desc 0 fun q hS hq => F'.cons (n + 1) (hf' q hS) (f'.monotone hq) ∘ₗ
      (F'.cons n (hf q hS) (h q) ∘ₗ φ.chains hf n q - prismTail n q)

/-- The prism operator of two comparable monotone maps. -/
def prism (n : ℕ) {p : P} (hp : p ∈ S) : F.chains S n p →ₗ[k] F'.chains S' (n + 1) (f' p) :=
  F'.cons n (hf p hp) (h p) ∘ₗ φ.chains hf n p - φ.prismTail hf hf' h n p

theorem prism_apply (n : ℕ) {p : P} (hp : p ∈ S) (y : F.chains S n p) :
    φ.prism hf hf' h n hp y =
      F'.cons n (hf p hp) (h p) (φ.chains hf n p y) - φ.prismTail hf hf' h n p y := rfl

@[simp]
theorem prismTail_coeff (n : ℕ) (p : P) (x : F.X n p) :
    φ.prismTail hf hf' h n p (F.coeff S n p x) = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact F.desc_coeff _ _ x

@[simp]
theorem prismTail_cons (n : ℕ) {p q : P} (hS : q ∈ S) (hq : q ≤ p) (y : F.chains S n q) :
    φ.prismTail hf hf' h (n + 1) p (F.cons n hS hq y) =
      F'.cons (n + 1) (hf' q hS) (f'.monotone hq) (φ.prism hf hf' h n hS y) :=
  F.desc_cons _ _ hS hq y

theorem res_prismTail (n : ℕ) {p q : P} (hq : p ≤ q) (y : F.chains S n p) :
    F'.resChains S' (n + 1) (f'.monotone hq) (φ.prismTail hf hf' h n p y) =
      φ.prismTail hf hf' h n q (F.resChains S n hq y) := by
  cases n with
  | zero => exact map_zero _
  | succ n =>
    refine LinearMap.congr_fun (f := F'.resChains S' (n + 2) _ ∘ₗ φ.prismTail hf hf' h (n + 1) p)
      (g := φ.prismTail hf hf' h (n + 1) q ∘ₗ F.resChains S (n + 1) hq)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y <;> simp

theorem res_prism (n : ℕ) {p q : P} (hp : p ∈ S) (hq : p ≤ q) (y : F.chains S n p) :
    F'.resChains S' (n + 1) (f'.monotone hq) (φ.prism hf hf' h n hp y) =
      F'.cons n (hf p hp) ((f.monotone hq).trans (h q)) (φ.chains hf n p y) -
        φ.prismTail hf hf' h n q (F.resChains S n hq y) := by
  rw [prism_apply, map_sub, F'.resChains_cons, res_prismTail]

theorem d_prism_of (n : ℕ) {p : P} (hp : p ∈ S) (y : F.chains S (n + 1) p)
    (e : F'.dChains S' (n + 1) (f' p) (φ.prismTail hf hf' h (n + 1) p y) +
        φ.prismTail hf hf' h n p (F.dChains S n p y) =
      F'.resChains S' (n + 1) (h p) (φ.chains hf (n + 1) p y) - φ'.chains hf' (n + 1) p y) :
    F'.dChains S' (n + 1) (f' p) (φ.prism hf hf' h (n + 1) hp y) +
      φ.prism hf hf' h n hp (F.dChains S n p y) = φ'.chains hf' (n + 1) p y := by
  rw [prism_apply, prism_apply, map_sub, F'.dChains_cons_succ, d_chains, eq_sub_of_add_eq e]
  abel

variable (hφ : ∀ n p x, F'.res n (h p) (φ.app n p x) = φ'.app n p x)

include hφ in
theorem d_prismTail (n : ℕ) (p : P) (y : F.chains S (n + 1) p) :
    F'.dChains S' (n + 1) (f' p) (φ.prismTail hf hf' h (n + 1) p y) +
        φ.prismTail hf hf' h n p (F.dChains S n p y) =
      F'.resChains S' (n + 1) (h p) (φ.chains hf (n + 1) p y) - φ'.chains hf' (n + 1) p y := by
  induction n generalizing p with
  | zero =>
    refine LinearMap.congr_fun (f := F'.dChains S' 1 _ ∘ₗ φ.prismTail hf hf' h 1 p +
      φ.prismTail hf hf' h 0 p ∘ₗ F.dChains S 0 p)
      (g := F'.resChains S' 1 (h p) ∘ₗ φ.chains hf 1 p - φ'.chains hf' 1 p)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [hφ]
    · have h₁ : F'.dChains S' 0 (f' r) (φ.prism hf hf' h 0 hS y) = φ'.chains hf' 0 r y := by
        rw [prism_apply, map_sub, F'.dChains_cons_zero]
        exact (sub_eq_self.2 (map_zero _)).trans (hφ 0 r y)
      have h₂ : ∀ p z, φ.prismTail hf hf' h 0 p z = 0 := fun _ _ => rfl
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h₂, add_zero,
        prismTail_cons, F'.dChains_cons_succ, h₁, prism_apply, h₂, sub_zero, F'.resChains_cons,
        LinearMap.sub_apply, LinearMap.comp_apply, chains_cons, F'.resChains_cons, chains_cons]
  | succ n ih =>
    refine LinearMap.congr_fun (f := F'.dChains S' (n + 2) _ ∘ₗ φ.prismTail hf hf' h (n + 2) p +
      φ.prismTail hf hf' h (n + 1) p ∘ₗ F.dChains S (n + 1) p)
      (g := F'.resChains S' (n + 2) (h p) ∘ₗ φ.chains hf (n + 2) p - φ'.chains hf' (n + 2) p)
      (F.hom_ext (fun x => ?_) fun r hS hr y => ?_) y
    · simp [hφ]
    · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, prismTail_cons,
        F'.dChains_cons_succ, φ.res_prism hf hf' h (n + 1) hS hr, F.dChains_cons_succ, map_sub,
        prismTail_cons, eq_sub_of_add_eq (φ.d_prism_of φ' hf hf' h n hS y (ih r y)), map_sub,
        LinearMap.sub_apply, LinearMap.comp_apply, chains_cons, F'.resChains_cons, chains_cons]
      abel

include hφ in
/-- **Comparable monotone maps** induce homotopic maps of homotopy colimits. -/
theorem homotopy_of_le {V : P} {V' : P'} (hV : f V ≤ V') (hV' : f' V ≤ V') :
    Nonempty (Homotopy (φ.hocolim hf hV) (φ'.hocolim hf' hV')) := by
  refine homotopy_hocolimHom _ _ _ _
    (K := fun n => F'.resChains S' (n + 1) hV' ∘ₗ φ.prismTail hf hf' h n V) (fun n x => ?_)
    fun n y => ?_
  · rw [LinearMap.comp_apply, prismTail_coeff, map_zero, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, F'.dChains_res, ← map_add,
      φ.d_prismTail φ' hf hf' h hφ, map_sub, F'.resChains_res]
    rfl

section Composites

variable {P₁ P₂ : Type v} [Preorder P₁] [Preorder P₂] {F₁ : Coefficients.{u, v, w} k P₁}
  {F₂ : Coefficients.{u, v, w} k P₂} {S₁ : Set P₁} {S₂ : Set P₂} {f₁ : P →o P₁} {f₂ : P →o P₂}
  {g₁ : P₁ →o P'} {g₂ : P₂ →o P'} {V : P} {V₁ : P₁} {V₂ : P₂} {V' : P'}

/-- Composites of monotone maps that are comparable induce homotopic maps. -/
theorem homotopy_comp_of_le (φ₁ : CoefficientsHom F F₁ f₁) (ψ₁ : CoefficientsHom F₁ F' g₁)
    (φ₂ : CoefficientsHom F F₂ f₂) (ψ₂ : CoefficientsHom F₂ F' g₂) (hf₁ : ∀ q ∈ S, f₁ q ∈ S₁)
    (hg₁ : ∀ q ∈ S₁, g₁ q ∈ S') (hf₂ : ∀ q ∈ S, f₂ q ∈ S₂) (hg₂ : ∀ q ∈ S₂, g₂ q ∈ S')
    (h : ∀ p, g₁ (f₁ p) ≤ g₂ (f₂ p)) (hφ : ∀ n p x, F'.res n (h p) (ψ₁.app n _ (φ₁.app n p x)) =
      ψ₂.app n _ (φ₂.app n p x)) (hV₁ : f₁ V ≤ V₁) (hV₁' : g₁ V₁ ≤ V') (hV₂ : f₂ V ≤ V₂)
    (hV₂' : g₂ V₂ ≤ V') : Nonempty (Homotopy (φ₁.hocolim hf₁ hV₁ ≫ ψ₁.hocolim hg₁ hV₁')
      (φ₂.hocolim hf₂ hV₂ ≫ ψ₂.hocolim hg₂ hV₂')) :=
  ⟨(Homotopy.ofEq (hocolim_comp φ₁ ψ₁ hf₁ hg₁ (fun q hq => hg₁ _ (hf₁ q hq)) hV₁ hV₁'
    ((g₁.monotone hV₁).trans hV₁')).symm).trans
    ((homotopy_of_le (φ₁.comp ψ₁) (φ₂.comp ψ₂) _ _ h hφ _ _).some.trans
      (Homotopy.ofEq (hocolim_comp φ₂ ψ₂ hf₂ hg₂ (fun q hq => hg₂ _ (hf₂ q hq)) hV₂ hV₂'
        ((g₂.monotone hV₂).trans hV₂'))))⟩

/-- Equal composites of monotone maps induce the same map. -/
theorem hocolim_comp_congr (φ₁ : CoefficientsHom F F₁ f₁) (ψ₁ : CoefficientsHom F₁ F' g₁)
    (φ₂ : CoefficientsHom F F₂ f₂) (ψ₂ : CoefficientsHom F₂ F' g₂) (hf₁ : ∀ q ∈ S, f₁ q ∈ S₁)
    (hg₁ : ∀ q ∈ S₁, g₁ q ∈ S') (hf₂ : ∀ q ∈ S, f₂ q ∈ S₂) (hg₂ : ∀ q ∈ S₂, g₂ q ∈ S')
    (h : ∀ p, g₁ (f₁ p) = g₂ (f₂ p)) (hφ : ∀ n p x, F'.res n (h p).le
      (ψ₁.app n _ (φ₁.app n p x)) = ψ₂.app n _ (φ₂.app n p x)) (hV₁ : f₁ V ≤ V₁)
    (hV₁' : g₁ V₁ ≤ V') (hV₂ : f₂ V ≤ V₂) (hV₂' : g₂ V₂ ≤ V') :
    φ₁.hocolim hf₁ hV₁ ≫ ψ₁.hocolim hg₁ hV₁' = φ₂.hocolim hf₂ hV₂ ≫ ψ₂.hocolim hg₂ hV₂' :=
  (hocolim_comp φ₁ ψ₁ hf₁ hg₁ (fun q hq => hg₁ _ (hf₁ q hq)) hV₁ hV₁'
    ((g₁.monotone hV₁).trans hV₁')).symm.trans
    ((hocolim_congr (φ₁.comp ψ₁) (φ₂.comp ψ₂) _ (fun q hq => hg₂ _ (hf₂ q hq)) h hφ _
      ((g₂.monotone hV₂).trans hV₂')).trans
        (hocolim_comp φ₂ ψ₂ hf₂ hg₂ (fun q hq => hg₂ _ (hf₂ q hq)) hV₂ hV₂'
          ((g₂.monotone hV₂).trans hV₂')))

/-- A composite of monotone maps that enlarges all elements induces a map homotopic to the
identity. -/
theorem homotopy_id_comp (φ : CoefficientsHom F F₁ f₁) {g : P₁ →o P} (ψ : CoefficientsHom F₁ F g)
    (hf : ∀ q ∈ S, f₁ q ∈ S₁) (hg : ∀ q ∈ S₁, g q ∈ S) (h : ∀ p, p ≤ g (f₁ p))
    (hφ : ∀ n p x, F.res n (h p) x = ψ.app n _ (φ.app n p x)) (hV : f₁ V ≤ V₁) (hV' : g V₁ ≤ V) :
    Nonempty (Homotopy (𝟙 (F.hocolim S V)) (φ.hocolim hf hV ≫ ψ.hocolim hg hV')) :=
  ⟨(Homotopy.ofEq (hocolim_id (F := F) (fun _ h => h) le_rfl).symm).trans
    ((homotopy_of_le (CoefficientsHom.id F) (φ.comp ψ) _ _ h hφ _ _).some.trans
      (Homotopy.ofEq (hocolim_comp φ ψ hf hg (fun q hq => hg _ (hf q hq)) hV hV'
        ((g.monotone hV).trans hV'))))⟩

end Composites

end FurtherProofs.BlobAction.CoefficientsHom

end
