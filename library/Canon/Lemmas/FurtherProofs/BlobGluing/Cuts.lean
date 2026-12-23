/-
Fields that split along blobs and the combinations that are null at them.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Exchange

/-!
# Fields cut along blobs

The fields of a manifold that split along a blob are given by their part on the blob and their part
outside of it.  The labels of a finite set of blobs are the combinations of fields that split along
these blobs and are null at each of them.  If the labels inside a blob form exact complexes, so do
those inside it in the presence of more blobs outside.

## Main definitions

* `FurtherProofs.BlobGluing.Cuts`: fields, blobs and the parts of the fields on the blobs.
* `FurtherProofs.BlobGluing.Cuts.labels`: the labels of a finite set of blobs.

## Main results

* `FurtherProofs.BlobGluing.Cuts.exactAt_labels`
-/

noncomputable section

namespace FurtherProofs.BlobGluing

open Finsupp

/-- The fields `F` of a manifold, the ways in which they split along the blobs `γ`, their parts on
the blobs and outside of them, and local relations. -/
structure Cuts (K γ F : Type*) [Field K] [DecidableEq γ] where
  /-- A blob lies inside another one. -/
  inside : γ → γ → Prop
  [order : IsStrictOrder γ inside]
  /-- The fields on a blob. -/
  Part : γ → Type
  /-- The fields outside a blob. -/
  Out : γ → Type
  /-- The boundary values of fields on a blob. -/
  Bd : γ → Type
  /-- The field splits along the blobs. -/
  IsCut : Finset γ → F → Prop
  /-- The part of a field on a blob. -/
  res : ∀ T, F → Part T
  /-- The part of a field outside a blob. -/
  out : ∀ T, F → Out T
  /-- The boundary value. -/
  bd : ∀ T, Part T → Bd T
  /-- The local relations. -/
  rel : ∀ T, Bd T → Submodule K (Part T →₀ K)
  isCut_mono : ∀ {P Q x}, P ⊆ Q → IsCut Q x → IsCut P x
  eq_of_parts : ∀ {T x x'}, IsCut {T} x → IsCut {T} x' → res T x = res T x' → out T x = out T x' →
    x = x'
  bd_eq : ∀ {T x x'}, IsCut {T} x → IsCut {T} x' → out T x = out T x' →
    bd T (res T x) = bd T (res T x')
  exists_exchange : ∀ {Q x T a}, IsCut Q x → T ∈ Q → (∀ p ∈ Q, ¬inside p T) →
    bd T a = bd T (res T x) → ∃ x', IsCut Q x' ∧ res T x' = a ∧ out T x' = out T x
  isCut_union : ∀ {Q P x x' T}, IsCut Q x → T ∈ Q → (∀ p ∈ Q, ¬inside p T) →
    (∀ p ∈ P, inside p T) → IsCut (insert T P) x' → res T x' = res T x → IsCut (Q ∪ P) x
  res_of_inside : ∀ {q T x y}, inside q T → IsCut {q, T} x → IsCut {q, T} y → res T x = res T y →
    res q x = res q y
  out_of_inside : ∀ {q T x x'}, inside q T → IsCut {q, T} x → IsCut {q, T} x' →
    out q x = out q x' → out T x = out T x'
  out_of_res : ∀ {q T x x' y y'}, inside q T → IsCut {q, T} x → IsCut {q, T} x' →
    IsCut {q, T} y → IsCut {q, T} y' → res T x = res T y → res T x' = res T y' →
      out q x = out q x' → out T y = out T y' → out q y = out q y'
  res_of_disjoint : ∀ {q T x x'}, ¬inside q T → ¬inside T q → q ≠ T → IsCut {q, T} x →
    IsCut {q, T} x' → out q x = out q x' → res T x = res T x'
  out_of_disjoint : ∀ {q T x x' y y'}, ¬inside q T → ¬inside T q → q ≠ T → IsCut {q, T} x →
    IsCut {q, T} x' → IsCut {q, T} y → IsCut {q, T} y' → out T x = out T y → out T x' = out T y' →
      res T y = res T y' → out q x = out q x' → out q y = out q y'
  ideal : ∀ {q T} {u : F →₀ K}, inside q T → (∀ x ∈ u.support, IsCut {q, T} x) →
    (∀ x ∈ u.support, innerPart (res q) (out q) (out q x) u ∈ rel q (bd q (res q x))) →
      ∀ x ∈ u.support, innerPart (res T) (out T) (out T x) u ∈ rel T (bd T (res T x))

namespace Cuts

section

variable {K γ F : Type*} [Field K] [DecidableEq γ] (C : Cuts K γ F)

/-- A combination of fields is **null** at a blob if the parts on the blob of the terms with the
same outer part are local relations. -/
def null (T : γ) : Submodule K (F →₀ K) where
  carrier := {u | ∀ x, C.IsCut {T} x →
    innerPart (C.res T) (C.out T) (C.out T x) u ∈ C.rel T (C.bd T (C.res T x))}
  zero_mem' x _ := by simp
  add_mem' hu hv x hx := by
    rw [map_add]
    exact add_mem (hu x hx) (hv x hx)
  smul_mem' r u hu x hx := by
    rw [map_smul]
    exact Submodule.smul_mem _ r (hu x hx)

/-- The **labels** of a set of blobs `Q`: combinations of fields of the family `S` that split along
`Q` and are null at each blob of `Q`. -/
def labels (S : Set F) (Q : Finset γ) : Submodule K (F →₀ K) :=
  supported K K {x | x ∈ S ∧ C.IsCut Q x} ⊓ ⨅ T ∈ Q, C.null T

variable {C} {S : Set F}

theorem mem_null {T : γ} {u : F →₀ K} : u ∈ C.null T ↔ ∀ x, C.IsCut {T} x →
    innerPart (C.res T) (C.out T) (C.out T x) u ∈ C.rel T (C.bd T (C.res T x)) := Iff.rfl

theorem mem_labels {Q : Finset γ} {u : F →₀ K} : u ∈ C.labels S Q ↔
    (∀ x ∈ u.support, x ∈ S ∧ C.IsCut Q x) ∧ ∀ T ∈ Q, u ∈ C.null T := by
  simp only [labels, Submodule.mem_inf, Submodule.mem_iInf]
  exact Iff.rfl

theorem labels_anti {P Q : Finset γ} (h : P ⊆ Q) : C.labels S Q ≤ C.labels S P := fun _ hu =>
  mem_labels.2 ⟨fun x hx => ((mem_labels.1 hu).1 x hx).imp_right (C.isCut_mono h),
    fun T hT => (mem_labels.1 hu).2 T (h hT)⟩

open scoped Classical in
theorem innerPart_eq_sum {α ρ : Type*} (i : F → α) (o : F → ρ) (r : ρ) (u : F →₀ K) :
    innerPart i o r u = ∑ x ∈ u.support.filter (fun x => o x = r), single (i x) (u x) := by
  rw [innerPart, linearCombination_apply, Finsupp.sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · rw [smul_single_one]
  · rw [smul_zero]

/-- Nullness has to be checked for the terms only. -/
theorem mem_null_iff_support {T : γ} {u : F →₀ K} (hu : ∀ x ∈ u.support, C.IsCut {T} x) :
    u ∈ C.null T ↔ ∀ x ∈ u.support,
      innerPart (C.res T) (C.out T) (C.out T x) u ∈ C.rel T (C.bd T (C.res T x)) := by
  classical
  refine ⟨fun h x hx => h x (hu x hx), fun h x hx => ?_⟩
  by_cases hx' : ∃ x' ∈ u.support, C.out T x' = C.out T x
  · obtain ⟨x', hx', hout⟩ := hx'
    rw [← hout, ← C.bd_eq (hu x' hx') hx hout]
    exact h x' hx'
  · rw [innerPart_eq_sum, Finset.filter_false_of_mem fun x' h' h => hx' ⟨x', h', h⟩,
      Finset.sum_empty]
    exact zero_mem _

theorem null_le_null {q T : γ} (h : C.inside q T) {u : F →₀ K}
    (hu : ∀ x ∈ u.support, C.IsCut {q, T} x) (hq : u ∈ C.null q) : u ∈ C.null T := by
  refine (mem_null_iff_support fun x hx => C.isCut_mono (by simp) (hu x hx)).2 (C.ideal h hu ?_)
  exact (mem_null_iff_support fun x hx => C.isCut_mono (by simp) (hu x hx)).1 hq

/-- Some of the terms of a null combination, all or none of those with the same outer part. -/
theorem filter_mem_null {T : γ} {u : F →₀ K} (hu : ∀ x ∈ u.support, C.IsCut {T} x)
    (hT : u ∈ C.null T) (Z : F → Prop) [DecidablePred Z]
    (hZ : ∀ x ∈ u.support, ∀ x' ∈ u.support, C.out T x = C.out T x' → Z x → Z x') :
    u.filter Z ∈ C.null T := by
  classical
  have hsub : ∀ x ∈ (u.filter Z).support, x ∈ u.support ∧ Z x := fun x hx => by
    rwa [support_filter, Finset.mem_filter] at hx
  refine (mem_null_iff_support fun x hx => hu x (hsub x hx).1).2 fun x hx => ?_
  obtain ⟨hxu, hxZ⟩ := hsub x hx
  convert (mem_null_iff_support hu).1 hT x hxu using 1
  rw [innerPart_eq_sum, innerPart_eq_sum, support_filter, Finset.filter_filter]
  refine (Finset.sum_congr rfl fun x' hx' => ?_).trans
    (Finset.sum_congr (Finset.filter_congr fun x' hx' => ?_) fun _ _ => rfl)
  · rw [filter_apply_pos _ _ (Finset.mem_filter.1 hx').2.1]
  · exact ⟨fun h => h.2, fun h => ⟨hZ x hxu x' hx' h.symm hxZ, h⟩⟩

/-- A combination is the sum of its parts on which a function is constant. -/
theorem sum_filter_eq {κ : Type*} [DecidableEq κ] (f : F → κ) (u : F →₀ K) :
    ∑ a ∈ u.support.image f, u.filter (fun x => f x = a) = u := by
  classical
  ext x
  rw [Finsupp.finsetSum_apply]
  simp only [filter_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 fun hx => h (Finset.mem_image_of_mem f hx)).symm

/-- A combination is null if it is so for a partition of its terms. -/
theorem mem_null_of_filter {κ : Type*} [DecidableEq κ] {T : γ} {u : F →₀ K} (f : F → κ)
    (h : ∀ x ∈ u.support, u.filter (fun x' => f x' = f x) ∈ C.null T) : u ∈ C.null T := by
  rw [← sum_filter_eq f u]
  refine Submodule.sum_mem _ fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  exact h x hx

/-- Changing the fields without changing the part on the blob and the relation of having the same
outer part. -/
theorem mapDomain_mem_null {T : γ} {u : F →₀ K} (hu : ∀ x ∈ u.support, C.IsCut {T} x)
    (hT : u ∈ C.null T) {g : F → F} (hg : ∀ x ∈ u.support, C.IsCut {T} (g x))
    (hres : ∀ x ∈ u.support, C.res T (g x) = C.res T x)
    (hout : ∀ x ∈ u.support, ∀ x' ∈ u.support,
      C.out T (g x) = C.out T (g x') ↔ C.out T x = C.out T x') :
    u.mapDomain g ∈ C.null T := by
  classical
  have hsub : ∀ y ∈ (u.mapDomain g).support, ∃ x ∈ u.support, g x = y := fun y hy =>
    Finset.mem_image.1 (mapDomain_support hy)
  refine (mem_null_iff_support fun y hy => ?_).2 fun y hy => ?_
  · obtain ⟨x, hx, rfl⟩ := hsub y hy
    exact hg x hx
  obtain ⟨x, hx, rfl⟩ := hsub y hy
  rw [hres x hx]
  convert (mem_null_iff_support hu).1 hT x hx using 1
  rw [innerPart, linearCombination_mapDomain, innerPart, linearCombination_apply,
    linearCombination_apply]
  refine Finsupp.sum_congr fun x' hx' => ?_
  simp only [Function.comp_apply, hres x' hx', hout x' hx' x hx]

open scoped Classical in
/-- The parts on `T` of the fields with the same outer part. -/
theorem innerPart_eq_mapDomain (T : γ) (x : F) (u : F →₀ K) :
    innerPart (C.res T) (C.out T) (C.out T x) u =
      (u.filter fun x' => C.out T x' = C.out T x).mapDomain (C.res T) := by
  rw [innerPart_eq_sum, mapDomain, Finsupp.sum, support_filter]
  exact Finset.sum_congr rfl fun x' hx' => by
    rw [filter_apply_pos (fun x' => C.out T x' = C.out T x) _ (Finset.mem_filter.1 hx').2]

/-- A field that splits along `T` is determined by its part on `T` and its outer part. -/
theorem mapDomain_res_injOn (T : γ) (x : F) : Set.InjOn (mapDomain (C.res T))
    {u : F →₀ K | ∀ x' ∈ u.support, C.IsCut {T} x' ∧ C.out T x' = C.out T x} :=
  fun _ hu _ hv h =>
  mapDomain_injOn {x' | C.IsCut {T} x' ∧ C.out T x' = C.out T x}
    (fun _ ha _ hb h => C.eq_of_parts ha.1 hb.1 h (ha.2.trans hb.2.symm)) hu hv h

/-- Labels inside `T` can be moved to another outer part with the same boundary value. -/
theorem exists_labels_move {Φ P : Finset γ} {T : γ} (hT : T ∈ Φ) (hmin : ∀ q ∈ Φ, ¬C.inside q T)
    (hP : ∀ q ∈ P, C.inside q T) {x x₁ : F} (hx : C.IsCut {T} x) (hx₁ : C.IsCut Φ x₁)
    (hb : C.bd T (C.res T x₁) = C.bd T (C.res T x)) {u : F →₀ K}
    (hu : u ∈ C.labels {y | C.out T y = C.out T x} (insert T P)) :
    ∃ w ∈ C.labels {y | C.out T y = C.out T x₁} (insert T P),
      (∀ y ∈ w.support, C.IsCut (Φ ∪ P) y) ∧ w.mapDomain (C.res T) = u.mapDomain (C.res T) := by
  classical
  obtain ⟨hu, hnull⟩ := mem_labels.1 hu
  have hTP : ∀ {y}, C.IsCut (insert T P) y → C.IsCut {T} y := fun hy =>
    C.isCut_mono (by simp) hy
  have hex : ∀ y ∈ u.support, ∃ y', C.IsCut (Φ ∪ P) y' ∧ C.res T y' = C.res T y ∧
      C.out T y' = C.out T x₁ := fun y hy => by
    obtain ⟨hyx, hyc⟩ := hu y hy
    obtain ⟨y', hy', hres, hout⟩ := C.exists_exchange hx₁ hT hmin
      ((C.bd_eq (hTP hyc) hx hyx).trans hb.symm)
    exact ⟨y', C.isCut_union hy' hT hmin hP hyc hres.symm, hres, hout⟩
  choose! φ hφ hres hout using hex
  have hsub : insert T P ⊆ Φ ∪ P := Finset.insert_subset (Finset.mem_union_left P hT)
    Finset.subset_union_right
  have hsupp : ∀ y ∈ (u.mapDomain φ).support, ∃ x ∈ u.support, φ x = y := fun y hy =>
    Finset.mem_image.1 (mapDomain_support hy)
  refine ⟨u.mapDomain φ, mem_labels.2 ⟨fun y hy => ?_, fun q hq => ?_⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hsupp y hy
    exact ⟨hout x hx, C.isCut_mono hsub (hφ x hx)⟩
  · have hcut : ∀ {y}, C.IsCut (insert T P) y → C.IsCut {q, T} y := fun hy =>
      C.isCut_mono (by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact hq
        · exact Finset.mem_singleton.1 hp ▸ Finset.mem_insert_self T P) hy
    have hq1 : ∀ {y}, C.IsCut (insert T P) y → C.IsCut {q} y := fun hy =>
      C.isCut_mono (Finset.singleton_subset_iff.2 hq) hy
    refine mapDomain_mem_null (fun y hy => hq1 (hu y hy).2) (hnull q hq)
      (fun y hy => hq1 (C.isCut_mono hsub (hφ y hy))) (fun y hy => ?_) fun y hy y' hy' => ?_
    · rcases Finset.mem_insert.1 hq with rfl | hqP
      · exact hres y hy
      · exact C.res_of_inside (hP q hqP) (hcut (C.isCut_mono hsub (hφ y hy))) (hcut (hu y hy).2)
          (hres y hy)
    · have hT1 : C.out T y = C.out T y' := (hu y hy).1.trans (hu y' hy').1.symm
      have hT2 : C.out T (φ y) = C.out T (φ y') := (hout y hy).trans (hout y' hy').symm
      rcases Finset.mem_insert.1 hq with rfl | hqP
      · exact iff_of_true hT2 hT1
      · have h1 := hcut (hu y hy).2
        have h2 := hcut (hu y' hy').2
        have h3 := hcut (C.isCut_mono hsub (hφ y hy))
        have h4 := hcut (C.isCut_mono hsub (hφ y' hy'))
        exact ⟨fun h => C.out_of_res (hP q hqP) h3 h4 h1 h2 (hres y hy) (hres y' hy') h hT1,
          fun h => C.out_of_res (hP q hqP) h1 h2 h3 h4 (hres y hy).symm (hres y' hy').symm h hT2⟩
  · obtain ⟨x, hx, rfl⟩ := hsupp y hy
    exact hφ x hx
  · rw [← mapDomain_comp]
    exact mapDomain_congr fun y hy => hres y hy

end

variable {K γ F : Type*} [Field K] [LinearOrder γ] {C : Cuts K γ F} {S : Set F}

/-- **Labels inside a blob.** If the labels inside an innermost blob `T` of `Φ` give exact
complexes, whatever the field outside `T` is, then so do the labels of `Φ` and blobs inside `T`. -/
theorem exactAt_labels {Φ : Finset γ} {T : γ} (hT : T ∈ Φ) (hmin : ∀ q ∈ Φ, ¬C.inside q T)
    (hS : ∀ x ∈ S, ∀ x', C.IsCut Φ x → C.IsCut Φ x' → C.out T x' = C.out T x → x' ∈ S)
    {A : Set γ} (hA : ∀ q ∈ A, C.inside q T) {e : ℕ}
    (h : ∀ x₀, C.IsCut Φ x₀ →
      ExactAt K A (fun P => C.labels {x | C.out T x = C.out T x₀} (insert T P)) e) :
    ExactAt K A (fun P => C.labels S (Φ ∪ P)) e := by
  classical
  let S' : Set F := {x | x ∈ S ∧ C.IsCut Φ x}
  have hΦ : ∀ {x}, C.IsCut Φ x → C.IsCut {T} x := fun hx =>
    C.isCut_mono (Finset.singleton_subset_iff.2 hT) hx
  have hTP : ∀ {P : Finset γ} {y}, C.IsCut (insert T P) y → C.IsCut {T} y := fun hy =>
    C.isCut_mono (by simp) hy
  have hpair : ∀ {q}, q ∈ Φ → ∀ {y}, C.IsCut Φ y → C.IsCut {q, T} y := fun hq _ hy =>
    C.isCut_mono (Finset.insert_subset hq (Finset.singleton_subset_iff.2 hT)) hy
  -- the labels inside `T` in terms of parts
  let E : C.Bd T → Finset γ → Submodule K (C.Part T →₀ K) := fun b P =>
    if h : ∃ x ∈ S', C.bd T (C.res T x) = b then
      (C.labels {x | C.out T x = C.out T h.choose} (insert T P)).map (lmapDomain K K (C.res T))
    else ⊥
  have hE : ∀ x ∈ S', ∃ x₁ ∈ S', C.bd T (C.res T x₁) = C.bd T (C.res T x) ∧
      ∀ P v, v ∈ E (C.bd T (C.res T x)) P ↔
        ∃ u ∈ C.labels {y | C.out T y = C.out T x₁} (insert T P), u.mapDomain (C.res T) = v :=
    fun x hx => by
      have h : ∃ x₁ ∈ S', C.bd T (C.res T x₁) = C.bd T (C.res T x) := ⟨x, hx, rfl⟩
      refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, fun P v => ?_⟩
      simp only [E]
      rw [dif_pos h]
      exact Submodule.mem_map
  have hE0 : ∀ b, (¬∃ x ∈ S', C.bd T (C.res T x) = b) → ∀ P, E b P = ⊥ := fun b hb P => dif_neg hb
  refine exactAt_of_exchange (S := S') (i := C.res T) (o := C.out T) (bd := C.bd T) (E := E)
    (N := ⨅ q ∈ Φ, ⨅ _ : ¬C.inside T q ∧ q ≠ T, C.null q)
    (fun x hx x' hx' => C.eq_of_parts (hΦ hx.2) (hΦ hx'.2))
    (fun x hx x' hx' => C.bd_eq (hΦ hx.2) (hΦ hx'.2)) (fun x hx a ha => ?_) (fun b P v hv => ?_)
    (fun u hu huS a a' haa' g hg => ?_) (fun P hP u => ?_) fun b => ?_
  · obtain ⟨x', hx', hres, hout⟩ := C.exists_exchange hx.2 hT hmin ha
    exact ⟨x', ⟨hS x hx.1 x' hx.2 hx' hout, hx'⟩, hres, hout⟩
  · by_cases hb : ∃ x ∈ S', C.bd T (C.res T x) = b
    · obtain ⟨x, hx, rfl⟩ := hb
      obtain ⟨x₁, hx₁, hb₁, hE⟩ := hE x hx
      obtain ⟨u, hu, rfl⟩ := (hE P v).1 hv
      intro a ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (mapDomain_support ha)
      obtain ⟨h1, h2⟩ := (mem_labels.1 hu).1 y hy
      exact (C.bd_eq (hTP h2) (hΦ hx₁.2) h1).trans hb₁
    · rw [hE0 b hb, Submodule.mem_bot] at hv
      exact hv ▸ zero_mem _
  · simp only [Submodule.mem_iInf] at hu ⊢
    intro q hq hqT
    have hdis := hmin q hq
    have huS' : ∀ x ∈ u.support, C.IsCut {q, T} x := fun x hx => hpair hq (huS hx).2
    have hu1 : ∀ x ∈ u.support, C.IsCut {q} x := fun x hx => C.isCut_mono (by simp) (huS' x hx)
    have hf := filter_mem_null hu1 (hu q hq hqT) (fun x => C.res T x = a) fun x hx x' hx' h h' =>
      (C.res_of_disjoint hdis hqT.1 hqT.2 (huS' x hx) (huS' x' hx') h).symm.trans h'
    have hsub : ∀ x ∈ (u.filter fun x => C.res T x = a).support, x ∈ u.support ∧ C.res T x = a :=
      fun x hx => by rwa [support_filter, Finset.mem_filter] at hx
    have hg' : ∀ x ∈ (u.filter fun x => C.res T x = a).support,
        C.IsCut {q, T} (g x) ∧ C.res T (g x) = a' ∧ C.out T (g x) = C.out T x := fun x hx => by
      obtain ⟨h1, h2⟩ := hg x (huS (hsub x hx).1) (hsub x hx).2
      exact ⟨hpair hq h1.2, h2⟩
    have hswap : ∀ {y}, C.IsCut {q, T} y → C.IsCut {T, q} y := fun hy =>
      Finset.pair_comm q T ▸ hy
    refine mapDomain_mem_null (fun x hx => hu1 x (hsub x hx).1) hf
      (fun x hx => C.isCut_mono (by simp) (hg' x hx).1) (fun x hx => ?_) fun x hx x' hx' => ?_
    · exact C.res_of_disjoint hqT.1 hdis hqT.2.symm (hswap (hg' x hx).1)
        (hswap (huS' x (hsub x hx).1)) (hg' x hx).2.2
    · have h1 := huS' x (hsub x hx).1
      have h2 := huS' x' (hsub x' hx').1
      obtain ⟨h3, h3r, h3o⟩ := hg' x hx
      obtain ⟨h4, h4r, h4o⟩ := hg' x' hx'
      exact ⟨C.out_of_disjoint hdis hqT.1 hqT.2 h3 h4 h1 h2 h3o h4o
          ((hsub x hx).2.trans (hsub x' hx').2.symm),
        C.out_of_disjoint hdis hqT.1 hqT.2 h1 h2 h3 h4 h3o.symm h4o.symm (h3r.trans h4r.symm)⟩
  · have hPT : ∀ q ∈ P, C.inside q T := fun q hq => hA q (hP hq)
    have hsub : insert T P ⊆ Φ ∪ P := Finset.insert_subset (Finset.mem_union_left P hT)
      Finset.subset_union_right
    simp only [Submodule.mem_iInf]
    constructor
    · intro hu
      obtain ⟨hu, hnull⟩ := mem_labels.1 hu
      refine ⟨fun x hx => ⟨(hu x hx).1, C.isCut_mono Finset.subset_union_left (hu x hx).2⟩,
        fun q hq _ => hnull q (Finset.mem_union_left P hq), fun x hx => ?_⟩
      obtain ⟨x₁, hx₁, hb, hE⟩ := hE x hx
      have hmem : (u.filter fun x' => C.out T x' = C.out T x) ∈
          C.labels {y | C.out T y = C.out T x} (insert T P) := by
        refine mem_labels.2 ⟨fun y hy => ?_, fun q hq => ?_⟩
        · rw [support_filter, Finset.mem_filter] at hy
          exact ⟨hy.2, C.isCut_mono hsub (hu y hy.1).2⟩
        · refine filter_mem_null (fun y hy => C.isCut_mono (Finset.singleton_subset_iff.2 (hsub hq))
            (hu y hy).2) (hnull q (hsub hq)) _ fun y hy y' hy' hyy' hyx => ?_
          rcases Finset.mem_insert.1 hq with rfl | hqP
          · exact hyy'.symm.trans hyx
          · have hc : ∀ y ∈ u.support, C.IsCut {q, T} y := fun y hy => C.isCut_mono
              (Finset.insert_subset (Finset.mem_union_right Φ hqP) (Finset.singleton_subset_iff.2
                (Finset.mem_union_left P hT))) (hu y hy).2
            exact (C.out_of_inside (hPT q hqP) (hc y hy) (hc y' hy') hyy').symm.trans hyx
      obtain ⟨w, hw, -, hwu⟩ := exists_labels_move hT hmin hPT (hΦ hx.2) hx₁.2 hb hmem
      exact (hE P _).2 ⟨w, hw, hwu.trans (innerPart_eq_mapDomain T x u).symm⟩
    · rintro ⟨huS, hN, hin⟩
      have key : ∀ x ∈ u.support, (u.filter fun x' => C.out T x' = C.out T x) ∈
          C.labels {y | C.out T y = C.out T x} (insert T P) ∧ C.IsCut (Φ ∪ P) x := fun x hx => by
        obtain ⟨x₁, hx₁, hb, hE⟩ := hE x (huS hx)
        obtain ⟨w, hw, hwu⟩ := (hE P _).1 (hin x (huS hx))
        obtain ⟨w', hw', hcut, hww⟩ :=
          exists_labels_move hT hmin hPT (hΦ hx₁.2) (huS hx).2 hb.symm hw
        have heq : w' = u.filter fun x' => C.out T x' = C.out T x := by
          refine mapDomain_res_injOn T x (fun y hy => ?_) (fun y hy => ?_)
            (hww.trans (hwu.trans (innerPart_eq_mapDomain T x u)))
          · exact ⟨hTP ((mem_labels.1 hw').1 y hy).2, ((mem_labels.1 hw').1 y hy).1⟩
          · rw [support_filter, Finset.mem_filter] at hy
            exact ⟨hΦ (huS hy.1).2, hy.2⟩
        refine ⟨heq ▸ hw', hcut x ?_⟩
        rw [heq, support_filter, Finset.mem_filter]
        exact ⟨hx, rfl⟩
      refine mem_labels.2 ⟨fun x hx => ⟨(huS hx).1, (key x hx).2⟩, fun q hq => ?_⟩
      have hin' : ∀ q ∈ insert T P, u ∈ C.null q := fun q hq =>
        mem_null_of_filter (C.out T) fun x hx => (mem_labels.1 (key x hx).1).2 q hq
      rcases Finset.mem_union.1 hq with hqΦ | hqP
      · rcases eq_or_ne q T with rfl | hne
        · exact hin' q (Finset.mem_insert_self q P)
        by_cases hTq : C.inside T q
        · refine null_le_null hTq (fun x hx => ?_) (hin' T (Finset.mem_insert_self T P))
          exact Finset.pair_comm q T ▸ hpair hqΦ (huS hx).2
        · exact hN q hqΦ ⟨hTq, hne⟩
      · exact hin' q (Finset.mem_insert_of_mem hqP)
  · by_cases hb : ∃ x ∈ S', C.bd T (C.res T x) = b
    · obtain ⟨x, hx, rfl⟩ := hb
      obtain ⟨x₁, hx₁, -, hE⟩ := hE x hx
      let fit : C.Part T → F := fun a =>
        if h : ∃ y, C.IsCut {T} y ∧ C.res T y = a ∧ C.out T y = C.out T x₁ then h.choose else x₁
      have hfit : ∀ y, C.IsCut {T} y → C.out T y = C.out T x₁ → fit (C.res T y) = y :=
        fun y hy hout => by
          have h : ∃ y', C.IsCut {T} y' ∧ C.res T y' = C.res T y ∧ C.out T y' = C.out T x₁ :=
            ⟨y, hy, rfl, hout⟩
          have h' := h.choose_spec
          rw [show fit (C.res T y) = h.choose from dif_pos h]
          exact C.eq_of_parts h'.1 hy h'.2.1 (h'.2.2.trans hout.symm)
      have hfu : ∀ P : Finset γ, ∀ u ∈ C.labels {y | C.out T y = C.out T x₁} (insert T P),
          (u.mapDomain (C.res T)).mapDomain fit = u := fun P u hu => by
        rw [← mapDomain_comp]
        conv_rhs => rw [← mapDomain_id (v := u)]
        exact mapDomain_congr fun y hy =>
          hfit y (hTP ((mem_labels.1 hu).1 y hy).2) ((mem_labels.1 hu).1 y hy).1
      refine exactAt_of_retract (ι := Unit) (fun _ => h x₁ hx₁.2) (fun _ => lmapDomain K K fit)
        (fun _ => lmapDomain K K (C.res T)) (fun _ P _ v hv => ?_) (fun _ P _ u hu => ?_)
        fun P _ v hv => ⟨{()}, fun S hS => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := (hE P v).1 hv
        rwa [lmapDomain_apply, hfu P u hu]
      · exact (hE P _).2 ⟨u, hu, rfl⟩
      · obtain rfl : S = {()} := Finset.Subset.antisymm (fun _ _ => by simp) hS
        obtain ⟨u, hu, rfl⟩ := (hE P v).1 hv
        rw [Finset.sum_singleton, lmapDomain_apply, lmapDomain_apply, hfu P u hu]
    · exact exactAt_of_eq_bot fun P _ => hE0 b hb P

end Cuts

end FurtherProofs.BlobGluing

end
