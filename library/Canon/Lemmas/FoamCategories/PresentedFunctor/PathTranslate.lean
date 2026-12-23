/-
Path models of two presented 2-categories that are related by a translation of diagrams.
-/
import Canon.Lemmas.Bicategory.PresentedPathGauge
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate

/-!
# Translations and path models

Diagrams of one presentation are translated into those of another one, letter by letter and
generator by generator, and so are the labels of two path models. If the translation of every
generator acts on translated paths like the generator, up to weights of the letters, then the
translations of all combinations of diagrams do.

* `FoamCat.pathTranslate`: the translation of paths, with weights.
* `FoamCat.pathOp_cellTranslate`: the operators of translated diagrams.
* `FoamCat.pathOp_cellTranslate_eq_zero_iff`: they vanish on the same paths.
-/

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ w

open PresentedBicategory

noncomputable section

namespace FoamCat

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₄} {X' : Type v₁} {L' : Type v₂}
  {G' : Type v₃} {Λ' : Type v₄} {k : Type w} [CommRing k] {K : Type u₅} [CommRing K]

section PathMap

variable (wt : L → Λ → Λ → K) (e : Λ → Λ')

/-- The translation of combinations of paths of a word: every label is replaced, and every path is
multiplied by its weight. -/
def pathTranslate (u : List L) : (List Λ →₀ K) →ₗ[K] (List Λ' →₀ K) :=
  Finsupp.lmapDomain K K (List.map e) ∘ₗ scale wt u

/-- The translation of one path. -/
theorem pathTranslate_single (u : List L) (s : List Λ) :
    pathTranslate wt e u (Finsupp.single s 1) =
      chainWeight wt u s • Finsupp.single (s.map e) 1 := by
  rw [pathTranslate, LinearMap.comp_apply, scale_single, map_smul]
  exact congrArg _ Finsupp.mapDomain_single

/-- The coefficients of a translated combination of paths. -/
theorem pathTranslate_apply (he : Function.Injective e) (u : List L) (v : List Λ →₀ K)
    (s : List Λ) : pathTranslate wt e u v (s.map e) = chainWeight wt u s * v s := by
  rw [pathTranslate, LinearMap.comp_apply, ← scale_apply]
  exact Finsupp.mapDomain_apply (List.map_injective_iff.2 he) _ s

/-- Two linear maps that agree on the elements of a set agree on their combinations. -/
theorem map_eq_of_mem_supported {ι M : Type*} [AddCommMonoid M] [Module K M] {S : Set ι}
    (T T' : (ι →₀ K) →ₗ[K] M)
    (h : ∀ s ∈ S, T (Finsupp.single s 1) = T' (Finsupp.single s 1)) {v : ι →₀ K}
    (hv : v ∈ Finsupp.supported K K S) : T v = T' v := by
  rw [Finsupp.supported_eq_span_single] at hv
  refine LinearMap.eqOn_span (s := (fun i => Finsupp.single i 1) '' S) ?_ hv
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

end PathMap

variable [Algebra k K] {act : L → X → X} {reg : G → X} {dom cod : G → List L} {ok : X → Λ → Prop}
  {step : L → Λ → Λ → Prop} {loc : G → List Λ → (List Λ →₀ K)} {act' : L' → X' → X'}
  {loc' : G' → List Λ' → (List Λ' →₀ K)} {f : L → L'} {θ : G → X' → PreCell k L' G'}
  {wt : L → Λ → Λ → K} {e : Λ → Λ'} {C : X → X' → Prop}

/-- Compatible objects are carried to compatible ones by the words that have paths. -/
theorem compatible_of_isPath (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
    (hC : ∀ l a y c d, C a y → ok a d → step l c d → C (act l a) (act' (f l) y)) {a : X} {y : X'}
    (hy : C a y) {u : List L} {s : List Λ} (hs : IsPath ok step a u s) :
    C (wordAct act u a) (wordAct act' (u.map f) y) := by
  induction u generalizing s with
  | nil => exact hy
  | cons l u ih =>
    obtain ⟨⟨c, d, s, rfl, h, hs⟩, z, hz, hok⟩ := hs
    have hz' : (d :: s).getLast? = some z := by simpa using hz
    exact hC l _ _ c d (ih ⟨hs, z, hz', hok⟩) (hs.ok_head hstep hz' hok) h

variable (hstep : ∀ l a c d, step l c d → ok a d → ok (act l a) c)
  (hloc : ∀ g t, IsPath ok step (reg g) (dom g) t →
    loc g t ∈ Finsupp.supported K K
      {t' | IsChain step (cod g) t' ∧ t'.head? = t.head? ∧ t'.getLast? = t.getLast?})
  (hC : ∀ l a y c d, C a y → ok a d → step l c d → C (act l a) (act' (f l) y))
  (hθ : ∀ g y t, C (reg g) y → IsPath ok step (reg g) (dom g) t →
    pathOp k loc' (θ g y) (pathTranslate wt e (dom g) (Finsupp.single t 1)) =
      pathTranslate wt e (cod g) (loc g t))
include hstep hloc hC hθ

/-- The operator of the translation of a layer. -/
theorem pathOp_cellTranslate_ι {a : X} {y : X'} (hy : C a y) {l : Layer L G}
    (h1 : reg l.2.1 = wordAct act l.2.2 a) {s : List Λ}
    (hs : IsPath ok step a (l.1 ++ dom l.2.1 ++ l.2.2) s) :
    pathOp k loc' (cellTranslate act' f θ y (FreeAlgebra.ι k l))
        (pathTranslate wt e (l.1 ++ dom l.2.1 ++ l.2.2) (Finsupp.single s 1)) =
      pathTranslate wt e (l.1 ++ cod l.2.1 ++ l.2.2)
        (labelOp loc l.1.length l.2.2.length l.2.1 (Finsupp.single s 1)) := by
  have hc : C (reg l.2.1) (wordAct act' (l.2.2.map f) y) := by
    obtain ⟨hs, z, hz, hok⟩ := hs
    obtain ⟨A, c, B, rfl, -, hB⟩ := isChain_append_iff.1 hs
    rw [h1]
    exact compatible_of_isPath hstep hC hy ⟨hB, z, by
      rwa [List.getLast?_append_of_ne_nil _ (by simp)] at hz, hok⟩
  obtain ⟨pre, m, post, rfl, hpre, hpost, hm, -⟩ := hs.exists_context hstep
  rw [← h1] at hm
  obtain ⟨c, t, rfl⟩ := hm.1.exists_cons
  obtain ⟨d, hd, -⟩ := hm.2
  obtain ⟨r, hr⟩ := exists_chainWeight_context wt (v := l.2.2) (post := post) hpre c d
  have he : ∀ t : List Λ, Finsupp.single ((pre ++ t ++ post).map e) (1 : K) =
      embed K (pre.map e) (post.map e) (Finsupp.single (t.map e) 1) := fun t => by
    rw [embed_single, List.map_append, List.map_append]
  rw [pathTranslate_single, hr _ _ hm.1.length_eq rfl hd, he, mul_smul, ← map_smul,
    ← pathTranslate_single, map_smul, cellTranslate_ι, ← LinearMap.comp_apply,
    pathOp_whisk_comp_embed loc' _ _ (by simpa using hpre) (by simpa using hpost),
    LinearMap.comp_apply, hθ _ _ _ hc hm, labelOp_single_context loc _ hpre hpost,
    ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.smul_apply]
  refine map_eq_of_mem_supported _ _ (fun t' ht' => ?_) (hloc _ _ hm)
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, embed_single,
    pathTranslate_single, pathTranslate_single, he, hr _ _ ht'.1.length_eq (ht'.2.1.trans rfl)
      (ht'.2.2.trans hd), map_smul, smul_smul]

/-- **The operators of translated diagrams** act on translated paths like the diagrams. -/
theorem pathOp_cellTranslate {a : X} {y : X'} (hy : C a y) {u v : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a u v) {x : List Λ →₀ K}
    (hx : x ∈ Finsupp.supported K K {s | IsPath ok step a u s}) :
    pathOp k loc' (cellTranslate act' f θ y m) (pathTranslate wt e u x) =
      pathTranslate wt e v (pathOp k loc m x) := by
  induction hm using Submodule.span_induction generalizing x with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    induction d generalizing u x with
    | nil =>
      rw [isDiag_nil_iff] at hd
      subst hd
      simp
    | cons l d ih =>
      obtain ⟨h1, h2, rfl, h4⟩ := isDiag_cons_iff.1 hd
      rw [List.map_cons, List.prod_cons, map_mul, pathOp_mul, pathOp_mul, LinearMap.comp_apply,
        LinearMap.comp_apply, ← ih (map_mem_of_forall_single _ (fun s hs => ?_) hx) h4]
      · congr 1
        rw [pathOp_ι, ← LinearMap.comp_apply, ← LinearMap.comp_apply]
        exact map_eq_of_mem_supported _ _
          (fun s hs => pathOp_cellTranslate_ι hstep hloc hC hθ hy h1 hs) hx
      · rw [pathOp_ι]
        exact labelOp_mem_paths hstep hloc h1 hs
  | zero => simp
  | add m n _ _ ihm ihn =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ihm hx,
      ihn hx]
  | smul c m _ ihm =>
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ihm hx,
      LinearMap.map_smul_of_tower]

variable [NoZeroDivisors K] [Nontrivial K] (hne : ∀ l c d, step l c d → wt l c d ≠ 0)
  (he : Function.Injective e)
include hne he

/-- **A combination of diagrams and its translation vanish on the same paths.** -/
theorem pathOp_cellTranslate_eq_zero_iff {a : X} {y : X'} (hy : C a y) {u v : List L}
    {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a u v) {s : List Λ}
    (hs : IsPath ok step a u s) :
    pathOp k loc' (cellTranslate act' f θ y m) (Finsupp.single (s.map e) 1) = 0 ↔
      pathOp k loc m (Finsupp.single s 1) = 0 := by
  have hw := chainWeight_ne_zero hne hs.1
  have hmem := Finsupp.single_mem_supported K (1 : K)
    (show s ∈ {s | IsPath ok step a u s} from hs)
  have h := pathOp_cellTranslate hstep hloc hC hθ hy hm hmem
  rw [pathTranslate_single, map_smul] at h
  constructor
  · intro h0
    rw [h0, smul_zero] at h
    ext t
    by_cases ht : IsPath ok step a v t
    · have h' := DFunLike.congr_fun h (t.map e)
      rw [pathTranslate_apply wt e he, Finsupp.zero_apply] at h'
      exact (mul_eq_zero.1 h'.symm).resolve_left (chainWeight_ne_zero hne ht.1)
    · exact Finsupp.notMem_support_iff.1 fun h' =>
        ht ((Finsupp.mem_supported K _).1 (pathOp_mem_paths hstep hloc hm hmem) h')
  · intro h0
    rw [h0, map_zero] at h
    ext t
    have h' := DFunLike.congr_fun h t
    rw [Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul] at h'
    exact (mul_eq_zero.1 h').resolve_left hw

end FoamCat
