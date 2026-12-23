/-
A cycle of the wound family whose image under the triangle map is no boundary.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.RankComparison
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# A cycle with an image that is no boundary

Let the generators be those of a falling and a returning part over a set of base points, and look at
the differentials for two positions of the basepoint on a set `G` of generators that no disc leaves.
If nothing leads from the returning to the falling part, the two differ at one base point `c` only,
the triangle map to the base is a bijection on the falling part and zero on the returning one, and
`c` is a cycle of the base and no boundary, then the comparison of cones applies: when the second
differential is exact on `G` and the first one is not, some cycle of the first one in `G` has an
image that is no boundary.

## Main results

* `FurtherProofs.ContactClass.exists_cycle_notMem_range`: the cycle.
-/

open Function LinearMap Finsupp

namespace FurtherProofs.ContactClass

variable {K X Y Z : Type*} [Field K]

/-- The values of a linear map on linear combinations. -/
private theorem apply_eq_sum (T : (X →₀ K) →ₗ[K] (Z →₀ K)) (v : X →₀ K) (z : Z) :
    T v z = v.sum fun x t => t * T (single x 1) z := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw,
      Finsupp.sum_add_index' (by simp) fun _ _ _ => add_mul _ _ _]
  | single x t =>
    rw [sum_single_index (zero_mul _), ← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- A value of a linear map is zero when it is for the generators of the combination. -/
private theorem apply_eq_zero {T : (X →₀ K) →ₗ[K] (Z →₀ K)} {v : X →₀ K} {z : Z}
    (h : ∀ x, v x ≠ 0 → T (single x 1) z = 0) : T v z = 0 := by
  rw [apply_eq_sum]
  exact Finset.sum_eq_zero fun x hx => mul_eq_zero_of_right _ (h x (mem_support_iff.1 hx))

variable [Finite Y] {f r : Y → X} {G : Set X} {c : Y} {δ δ' : (X →₀ K) →ₗ[K] (X →₀ K)}
  {Φ : (X →₀ K) →ₗ[K] (Y →₀ K)} {D : (Y →₀ K) →ₗ[K] (Y →₀ K)}

/-- **The selected cycle.** -/
theorem exists_cycle_notMem_range (hf : Injective f) (hr : Injective r) (hfr : ∀ y y', f y ≠ r y')
    (hG : ∀ x ∈ G, (∃ y, f y = x) ∨ ∃ y, r y = x) (hGr : ∀ y, f y ∈ G ↔ r y ∈ G) (hc : f c ∈ G)
    (hL : ∀ y x, δ (single (f y) 1) x ≠ 0 → (∃ y', f y' = x) ∨ ∃ y', r y' = x)
    (hδ : ∀ x, δ (δ x) = 0) (hδ' : ∀ x, δ' (δ' x) = 0)
    (hGδ : ∀ x x', δ (single x 1) x' ≠ 0 → (x ∈ G ↔ x' ∈ G))
    (hGδ' : ∀ x x', δ' (single x 1) x' ≠ 0 → (x ∈ G ↔ x' ∈ G))
    (hrf : ∀ y y', δ (single (r y) 1) (f y') = 0) (hrf' : ∀ y y', δ' (single (r y) 1) (f y') = 0)
    (hff : ∀ y y', δ' (single (f y) 1) (f y') = δ (single (f y) 1) (f y'))
    (hrr : ∀ y y', y ≠ c → y' ≠ c → δ' (single (r y) 1) (r y') = δ (single (r y) 1) (r y'))
    (hrc : ∀ y, y ≠ c → δ' (single (r c) 1) (r y) = 0)
    (hfc : ∀ y, y ≠ c → δ' (single (f c) 1) (r y) = 0)
    (hΦ : ∀ x, Φ (δ x) = D (Φ x)) (hΦr : ∀ y, Φ (single (r y) 1) = 0)
    (hΦf : Bijective fun v => Φ (mapDomain f v)) (hΦc : Φ (single (f c) 1) = single c 1)
    (hDc : D (single c 1) = 0) (hcD : single c 1 ∉ range D)
    (hex : ∀ x, (∀ z ∉ G, x z = 0) → δ' x = 0 → ∃ y, (∀ z ∉ G, y z = 0) ∧ δ' y = x)
    (hne : ∃ x, (∀ z ∉ G, x z = 0) ∧ δ x = 0 ∧ ∀ y, (∀ z ∉ G, y z = 0) → δ y ≠ x) :
    ∃ x, (∀ z ∉ G, x z = 0) ∧ δ x = 0 ∧ Φ x ∉ range D := by
  classical
  have hfA : Injective fun y : {y // f y ∈ G} => f y := hf.comp Subtype.val_injective
  have hrA : Injective fun y : {y // f y ∈ G} => r y := hr.comp Subtype.val_injective
  -- the two parts of a combination in `G`
  let F := lmapDomain K K fun y : {y // f y ∈ G} => f y
  let R := lmapDomain K K fun y : {y // f y ∈ G} => r y
  let F' : (X →₀ K) →ₗ[K] ({y // f y ∈ G} →₀ K) := lcomapDomain _ hfA
  let R' : (X →₀ K) →ₗ[K] ({y // f y ∈ G} →₀ K) := lcomapDomain _ hrA
  have hF : ∀ b y, F b (f y) = if h : f y ∈ G then b ⟨y, h⟩ else 0 := fun b y => by
    split_ifs with h
    · exact mapDomain_apply hfA b ⟨y, h⟩
    · exact mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => h (hz ▸ z.2)
  have hR : ∀ b y, R b (r y) = if h : f y ∈ G then b ⟨y, h⟩ else 0 := fun b y => by
    split_ifs with h
    · exact mapDomain_apply hrA b ⟨y, h⟩
    · exact mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => h (hr hz ▸ z.2)
  have hFr : ∀ b y, F b (r y) = 0 := fun b y =>
    mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hfr z y hz
  have hRf : ∀ b y, R b (f y) = 0 := fun b y =>
    mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hfr y z hz.symm
  have hsup : ∀ a b, ∀ z ∉ G, (R a + F b) z = 0 := fun a b z hz => by
    have h1 : R a z = 0 := mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hz (hy ▸ (hGr y).1 y.2)
    have h2 : F b z = 0 := mapDomain_of_notMem_range _ _ fun ⟨y, hy⟩ => hz (hy ▸ y.2)
    rw [Finsupp.add_apply, h1, h2, add_zero]
  have hparts : ∀ x : X →₀ K, (∀ z ∉ G, x z = 0) → R (R' x) + F (F' x) = x := fun x hx => by
    ext z
    by_cases hz : z ∈ G
    · rcases hG z hz with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [Finsupp.add_apply, hRf, zero_add, hF, dif_pos hz]; rfl
      · rw [Finsupp.add_apply, hFr, add_zero, hR, dif_pos ((hGr y).2 hz)]; rfl
    · rw [hsup _ _ z hz, hx z hz]
  -- a differential on these parts
  have hcone : ∀ T : (X →₀ K) →ₗ[K] (X →₀ K), (∀ x x', T (single x 1) x' ≠ 0 → (x ∈ G ↔ x' ∈ G)) →
      (∀ y y', T (single (r y) 1) (f y') = 0) → ∀ a b, T (R a + F b) =
        R (R' (T (R a)) + R' (T (F b))) + F (F' (T (F b))) := fun T hT hT' a b => by
    have h0 : F' (T (R a)) = 0 := Finsupp.ext fun y =>
      apply_eq_zero (T := T ∘ₗ R) (z := f y) fun y' _ => by
        rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, hT']
    rw [← hparts (T (R a + F b)) fun z hz => apply_eq_zero fun x hx => by
      by_contra hx'
      exact hx (hsup a b x (mt (hT x z hx').1 hz)), map_add T, map_add R', map_add F', h0, zero_add]
  have hinj : ∀ v : ({y // f y ∈ G} →₀ K) × ({y // f y ∈ G} →₀ K), R v.1 + F v.2 = 0 → v = 0 := by
    rintro ⟨a, b⟩ h
    refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_)
    · have := DFunLike.congr_fun h (r y)
      rwa [Finsupp.add_apply, hFr, add_zero, hR, dif_pos y.2] at this
    · have := DFunLike.congr_fun h (f y)
      rwa [Finsupp.add_apply, hRf, zero_add, hF, dif_pos y.2] at this
  let S := R' ∘ₗ δ ∘ₗ R
  let M := R' ∘ₗ δ ∘ₗ F
  let U := F' ∘ₗ δ ∘ₗ F
  let S' := R' ∘ₗ δ' ∘ₗ R
  let M' := R' ∘ₗ δ' ∘ₗ F
  have hE : ∀ v, δ (R v.1 + F v.2) = R (coneMap S M U v).1 + F (coneMap S M U v).2 := fun v =>
    hcone δ hGδ hrf v.1 v.2
  have hU : F' ∘ₗ δ' ∘ₗ F = U := Finsupp.lhom_ext' fun y => LinearMap.ext_ring <|
    Finsupp.ext fun y' => by
      change δ' (F (single y 1)) (f y') = δ (F (single y 1)) (f y')
      rw [lmapDomain_apply, mapDomain_single, hff]
  have hE' : ∀ v, δ' (R v.1 + F v.2) = R (coneMap S' M' U v).1 + F (coneMap S' M' U v).2 :=
    fun v => by
      rw [hcone δ' hGδ' hrf' v.1 v.2, coneMap, ← hU]
      rfl
  have hΦR : ∀ a, Φ (R a) = 0 := fun a => Finsupp.ext fun z =>
    apply_eq_zero (T := Φ ∘ₗ R) fun y _ => by
      rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, hΦr, Finsupp.zero_apply]
  have hFe : Φ (F (single ⟨c, hc⟩ 1)) = single c 1 := by
    rw [lmapDomain_apply, mapDomain_single, hΦc]
  have hΦU : ∀ v, Φ (F (U v)) = D (Φ (F v)) := fun v => by
    rw [← hΦ, ← zero_add (F v), ← map_zero R, hE (0, v), map_add Φ, hΦR, zero_add]
    rfl
  have hΦF : ∀ w, Φ (F w) = 0 → w = 0 := fun w hw => by
    refine mapDomain_injective Subtype.val_injective (hΦf.1 ?_)
    change Φ (mapDomain f (mapDomain Subtype.val w)) = Φ (mapDomain f (mapDomain Subtype.val 0))
    rw [← mapDomain_comp, mapDomain_zero, mapDomain_zero, map_zero]
    exact hw
  have hspan : ∀ w : {y // f y ∈ G} →₀ K, (∀ y, y.1 ≠ c → w y = 0) →
      w ∈ Submodule.span K {single (⟨c, hc⟩ : {y // f y ∈ G}) (1 : K)} := fun w hw => by
    refine Submodule.mem_span_singleton.2 ⟨w ⟨c, hc⟩, Finsupp.ext fun y => ?_⟩
    rw [smul_single_one]
    rcases eq_or_ne y ⟨c, hc⟩ with rfl | hy
    · rw [single_eq_same]
    · rw [single_eq_of_ne hy, hw y fun h => hy (Subtype.ext h)]
  have hsq' : ∀ x, coneMap S' M' U (coneMap S' M' U x) = 0 := fun x =>
    hinj _ (by rw [← hE', ← hE', hδ'])
  obtain ⟨a, b, hab, hb⟩ := exists_coneMap_eq_zero_notMem_range (e := single ⟨c, hc⟩ 1)
    (p := lapply ⟨c, hc⟩) (S := S) (M := M) (U := U) (S' := S') (M' := M') (by simp)
    (fun x => hinj _ (by rw [← hE, ← hE, hδ])) hsq'
    (fun v hv => hspan _ fun y hy => apply_eq_zero (T := S' - S) fun x hx => by
      have hxc : x.1 ≠ c := fun h => hx (by rwa [show x = ⟨c, hc⟩ from Subtype.ext h])
      change δ' (R (single x 1)) (r y) - δ (R (single x 1)) (r y) = 0
      rw [lmapDomain_apply, mapDomain_single, hrr x y hxc hy, sub_self])
    (by
      obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 (hspan (S' (single ⟨c, hc⟩ 1)) fun y hy => by
        change δ' (R (single _ 1)) (r y) = 0
        rw [lmapDomain_apply, mapDomain_single, hrc y hy])
      have h := congrArg Prod.fst (hsq' (single ⟨c, hc⟩ 1, 0))
      simp only [coneMap_apply, map_zero, add_zero, ← hl, map_smul] at h
      rw [← hl, (smul_eq_zero.1 h).elim id fun h' => (smul_eq_zero.1 h').resolve_right (by simp),
        zero_smul])
    (hspan _ fun y hy => by
      change δ' (F (single _ 1)) (r y) = 0
      rw [lmapDomain_apply, mapDomain_single, hfc y hy])
    (hΦF _ (by rw [hΦU, hFe, hDc])) (fun ⟨v, hv⟩ => hcD ⟨Φ (F v), by rw [← hΦU, hv, hFe]⟩)
    (fun x hx => by
      obtain ⟨y, hy, hyx⟩ := hex (R x.1 + F x.2) (hsup _ _) (by
        rw [hE', hx, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, add_zero])
      refine ⟨(R' y, F' y), sub_eq_zero.1 (hinj _ ?_)⟩
      rw [Prod.fst_sub, Prod.snd_sub, map_sub, map_sub, sub_add_sub_comm, ← hE', hparts y hy, hyx,
        sub_self])
    (by
      obtain ⟨x, hx, hx0, hx'⟩ := hne
      refine ⟨(R' x, F' x), hinj _ (by rw [← hE, hparts x hx, hx0]), fun ⟨v, hv⟩ => ?_⟩
      exact hx' (R v.1 + F v.2) (hsup _ _) (by rw [hE, hv, hparts x hx]))
  refine ⟨R a + F b, hsup a b, by
    rw [hE (a, b), hab, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, add_zero], ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨u, rfl⟩ := hΦf.2 v
  -- the falling part of the differential
  have h1 : Φ (mapDomain f (mapDomain Subtype.val b)) =
      Φ (mapDomain f (comapDomain f (δ (mapDomain f u)) hf.injOn)) := by
    have h2 : Φ (δ (mapDomain f u) - mapDomain f (comapDomain f (δ (mapDomain f u)) hf.injOn)) =
        0 := Finsupp.ext fun z => apply_eq_zero fun x hx => by
      rcases em (∃ y, f y = x) with ⟨y, rfl⟩ | hx'
      · exact absurd (by rw [Finsupp.sub_apply, mapDomain_apply hf, comapDomain_apply, sub_self]) hx
      · rw [Finsupp.sub_apply, mapDomain_of_notMem_range _ _ hx', sub_zero] at hx
        by_contra hz
        refine hx (apply_eq_zero (T := δ ∘ₗ lmapDomain K K f) fun y _ => ?_)
        rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
        by_contra h
        rcases hL y x h with h | ⟨y', rfl⟩
        · exact hx' h
        · exact hz (by rw [hΦr, Finsupp.zero_apply])
    rw [map_sub, sub_eq_zero, hΦ] at h2
    rw [← h2, ← mapDomain_comp]
    exact (hv.trans (by rw [map_add, hΦR, zero_add]; rfl)).symm
  refine hb ⟨comapDomain Subtype.val u Subtype.val_injective.injOn, Finsupp.ext fun y => ?_⟩
  have h3 := DFunLike.congr_fun (hΦf.1 h1) y.1
  rw [mapDomain_apply Subtype.val_injective, comapDomain_apply] at h3
  rw [h3, ← sub_eq_zero]
  change (δ (F _) - δ (mapDomain f u)) (f y) = 0
  rw [← map_sub]
  refine apply_eq_zero fun x hx => ?_
  by_contra hx'
  rcases hG x ((hGδ x _ hx').2 y.2) with ⟨y', rfl⟩ | ⟨y', rfl⟩
  · refine hx ?_
    rw [Finsupp.sub_apply, hF, dif_pos ((hGδ _ _ hx').2 y.2), mapDomain_apply hf,
      comapDomain_apply, sub_self]
  · refine hx ?_
    rw [Finsupp.sub_apply, hFr, mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hfr z y' hz, sub_zero]

end FurtherProofs.ContactClass
