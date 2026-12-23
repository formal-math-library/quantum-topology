/-
Functions of the two ends of a path.
-/
import Canon.Lemmas.FoamCategories.SymModel.PathState

/-!
# Functions of the ends in a path model

Operators of a path model keep the two ends of every path, so they commute with the
multiplication by a function that sees only the two ends.

* `FoamCat.SymModel.scalePaths`: the multiplication by a function on paths.
* `FoamCat.SymModel.stateOp_scalePaths`: the operators commute with it.
-/

namespace FoamCat.SymModel

open PresentedBicategory

universe u₁ u₂ u₃ u₄ u₅

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]

/-- The multiplication of a combination of paths by a function, path by path. -/
noncomputable def scalePaths (φ : List Λ → k) : (List Λ →₀ k) →ₗ[k] (List Λ →₀ k) :=
  Finsupp.lift _ k _ fun s => Finsupp.single s (φ s)

/-- The multiplication on a single path. -/
@[simp]
theorem scalePaths_single (φ : List Λ → k) (s : List Λ) (a : k) :
    scalePaths φ (Finsupp.single s a) = Finsupp.single s (φ s * a) := by
  simp [scalePaths, mul_comm]

/-- The coefficients after multiplication. -/
theorem scalePaths_apply (φ : List Λ → k) (v : List Λ →₀ k) (s : List Λ) :
    scalePaths φ v s = φ s * v s := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp [hu, hw, mul_add]
  | single t a =>
    rw [scalePaths_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]

/-- The function sees only the two ends of a path. -/
def SeesOnlyEnds (φ : List Λ → k) : Prop :=
  ∀ s s', s.head? = s'.head? → s.getLast? = s'.getLast? → φ s = φ s'

variable {step : L → Λ → Λ → Prop} {ok : X → Λ → Prop} {act : L → X → X} {reg : G → X}
  {dom cod : G → List L} {loc : G → List Λ → (List Λ →₀ k)}
  (hok : StepsAllowed step ok act) (hloc : KeepsEnds step ok reg dom cod loc)
  {φ : List Λ → k} (hφ : SeesOnlyEnds φ)
include hok hloc hφ

/-- The operator of a layer commutes with a function of the ends. -/
theorem labelOp_scalePaths {a : X} {l : Layer L G} (h1 : reg l.2.1 = wordAct act l.2.2 a)
    {s : List Λ} (hs : IsPathState step ok a (l.1 ++ dom l.2.1 ++ l.2.2) s) :
    labelOp loc l.1.length l.2.2.length l.2.1 (scalePaths φ (Finsupp.single s 1)) =
      scalePaths φ (labelOp loc l.1.length l.2.2.length l.2.1 (Finsupp.single s 1)) := by
  obtain ⟨c, c₁, c₂, c₃, pre, t, post, rfl, hpre, hpost, hc, hc₁, hu, hx, hv⟩ :=
    hs.exists_context hok
  rw [scalePaths_single, mul_one, ← Finsupp.smul_single_one, map_smul,
    labelOp_single_context loc _ hpre hpost]
  refine map_eq_of_forall_single (φ (pre ++ t ++ post) • embed k pre post)
    (scalePaths φ ∘ₗ embed k pre post) (fun t' ht' => ?_) (hloc _ t c₁ c₂ (h1 ▸ hc₁) hx)
  obtain ⟨q, rfl⟩ := IsPath.exists_concat ht'
  obtain ⟨q', hq'⟩ := IsPath.exists_cons ht'
  obtain ⟨r, rfl⟩ := IsPath.exists_concat hx
  obtain ⟨r', hr'⟩ := IsPath.exists_cons hx
  have e : φ (pre ++ (q ++ [c₁]) ++ post) = φ (pre ++ (r ++ [c₁]) ++ post) := by
    refine hφ _ _ ?_ ?_
    · cases pre with
      | nil => rw [hq', hr']; rfl
      | cons p pre => rfl
    · simp [List.getLast?_cons]
  rw [LinearMap.smul_apply, LinearMap.comp_apply, embed_single, scalePaths_single, mul_one, e,
    Finsupp.smul_single_one]

/-- **The operators commute with functions of the ends.** -/
theorem stateOp_scalePaths {a : X} {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) {v : List Λ →₀ k}
    (hv : v ∈ Finsupp.supported k k {s | IsPathState step ok a x s}) :
    stateOp loc m (scalePaths φ v) = scalePaths φ (stateOp loc m v) := by
  induction hm using Submodule.span_induction generalizing v with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing x v with
    | nil => simp
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
      have e := map_eq_of_forall_single
        (labelOp loc l.1.length l.2.2.length l.2.1 ∘ₗ scalePaths φ)
        (scalePaths φ ∘ₗ labelOp loc l.1.length l.2.2.length l.2.1)
        (fun s hs => labelOp_scalePaths hok hloc hφ h1 hs) hv
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at e
      rw [List.map_cons, List.prod_cons, stateOp_mul, LinearMap.comp_apply, LinearMap.comp_apply,
        stateOp_ι, e]
      exact ih (map_mem_of_forall_single _
        (fun s hs => labelOp_mem_pathStates hok hloc h1 hs) hv) h4
  | zero => simp
  | add m n _ _ ihm ihn => simp [ihm hv, ihn hv]
  | smul c m _ ihm => simp [ihm hv]

end FoamCat.SymModel
