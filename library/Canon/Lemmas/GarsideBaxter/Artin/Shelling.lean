import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization
import Canon.Lemmas.GarsideBaxter.Artin.TriangularBasis
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Shellability from the sign properties of the Euler form

Let `w` be an element of a Coxeter group, `E` a bilinear form, `root` a choice of a root for each
reflection below `w` and `d` a linear form. A key on these reflections is an *axial order* when
it puts first the roots with `d > 0`, then those with `d = 0`, then those with `d < 0`, when
`E (root s) (root t) ≤ 0 ≤ E (root t) (root s)` for `s` before `t` outside the middle part, and
when the middle part satisfies the same after a change of signs, two roots that differ by a
multiple of `δ` excepted. Then increasing reduced factorisations begin with the least and end
with the greatest reflection below their product, so that the key shells the interval `[1, w]`.
The axial orderings of Paolini and Salvetti are of this kind; the argument here uses the Euler
form in place of the geometry of axial chambers. For `d = 0` and `δ = 0` it covers finite groups.

## Main definitions

* `GarsideBaxter.IsAxialOrder`: the sign properties.

## Main results

* `GarsideBaxter.IsAxialOrder.key_first_le`, `GarsideBaxter.IsAxialOrder.key_le_last`: the first
  and last letters of an increasing factorisation.
* `GarsideBaxter.IsAxialOrder.hasLeastFirst`: the shellability criterion holds.
-/

namespace GarsideBaxter

variable {B W V α : Type*} [Group W] [AddCommGroup V] [Module ℝ V] [LinearOrder α]
  {M : CoxeterMatrix B}

/-- The sign properties of a key on the reflections below `w`, with respect to a choice `root` of
roots, a form `E`, a linear form `d`, signs `sgn` and a vector `δ`. -/
structure IsAxialOrder (cs : CoxeterSystem M W) (w : W) (E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (d : V →ₗ[ℝ] ℝ)
    (δ : V) (root : W → V) (sgn : W → ℝ) (key : W → α) : Prop where
  injOn : Set.InjOn key {t | IsReflectionBelow cs w t}
  apply_self : ∀ t, IsReflectionBelow cs w t → E (root t) (root t) = 1
  apply_delta : ∀ v, E v δ = -d v
  sgn_eq : ∀ t, IsReflectionBelow cs w t → sgn t = 1 ∨ sgn t = -1
  root_inj : ∀ s t, IsReflectionBelow cs w s → IsReflectionBelow cs w t →
    root t = root s ∨ root t = -root s → s = t
  sign_mono : ∀ s t, IsReflectionBelow cs w s → IsReflectionBelow cs w t → key s < key t →
    (0 < d (root t) → 0 < d (root s)) ∧ (d (root s) < 0 → d (root t) < 0)
  vertical : ∀ s t, IsReflectionBelow cs w s → IsReflectionBelow cs w t → key s < key t →
    ¬(d (root s) = 0 ∧ d (root t) = 0) → E (root s) (root t) ≤ 0 ∧ 0 ≤ E (root t) (root s)
  horizontal : ∀ s t, IsReflectionBelow cs w s → IsReflectionBelow cs w t → key s < key t →
    d (root s) = 0 → d (root t) = 0 →
      (E (sgn s • root s) (sgn t • root t) ≤ 0 ∧ 0 ≤ E (sgn t • root t) (sgn s • root s)) ∨
        sgn t • root t - sgn s • root s ∈ Submodule.span ℝ {δ}
  triangular : ∀ u ∈ reflectionInterval cs w, ∀ l, IsReducedFactorization cs u l →
    l.Pairwise fun s t ↦ E (root t) (root s) = 0
  mem_span : ∀ u ∈ reflectionInterval cs w, ∀ l, IsReducedFactorization cs u l →
    ∀ s, IsReflectionBelow cs u s → root s ∈ Submodule.span ℝ (root '' {t | t ∈ l})

variable {cs : CoxeterSystem M W} {w : W} {E : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {d : V →ₗ[ℝ] ℝ} {δ : V}
  {root : W → V} {sgn : W → ℝ} {key : W → α}

/-- An axial order restricted to a horizontal span: no root of the span precedes, or follows, all
members of a horizontal increasing family. -/
theorem IsAxialOrder.not_forall_key_lt_or_gt (h : IsAxialOrder cs w E d δ root sgn key) {ι : Type*}
    [Fintype ι] [LinearOrder ι] {t : ι → W} (ht : ∀ j, IsReflectionBelow cs w (t j))
    (hinc : StrictMono (key ∘ t)) (htri : ∀ i j, i < j → E (root (t j)) (root (t i)) = 0)
    (hd : ∀ j, d (root (t j)) = 0) {s : W} (hs : IsReflectionBelow cs w s)
    (hds : d (root s) = 0) (hmem : root s ∈ Submodule.span ℝ (Set.range (root ∘ t))) :
    ¬((∀ j, key s < key (t j)) ∨ ∀ j, key (t j) < key s) := by
  have hsq : ∀ {x}, IsReflectionBelow cs w x → sgn x * sgn x = 1 := fun hx ↦ by
    rcases h.sgn_eq _ hx with e | e <;> simp [e]
  set g : ι → V := fun j ↦ sgn (t j) • root (t j) with hg
  set a : V := sgn s • root s with ha
  have hgspan : ∀ j, g j ∈ Submodule.span ℝ (Set.range g) := fun j ↦
    Submodule.subset_span ⟨j, rfl⟩
  have hamem : a ∈ Submodule.span ℝ (Set.range g) := by
    refine Submodule.smul_mem _ _ (Submodule.span_le.2 ?_ hmem)
    rintro _ ⟨j, rfl⟩
    have : root (t j) = sgn (t j) • g j := by
      simp only [hg, smul_smul, hsq (ht j), one_smul]
    simpa [Function.comp, this] using Submodule.smul_mem _ (sgn (t j)) (hgspan j)
  have htri' : ∀ i j, i < j → E (g j) (g i) = 0 := fun i j hij ↦ by simp [hg, htri i j hij]
  have hdiag : ∀ j, 0 < E (g j) (g j) := fun j ↦ by
    simp [hg, h.apply_self _ (ht j), hsq (ht j)]
  -- two roots of the span that differ by a multiple of `δ` belong to one reflection
  have hpar : ∀ x y, IsReflectionBelow cs w x → IsReflectionBelow cs w y →
      sgn x • root x ∈ Submodule.span ℝ (Set.range g) →
      sgn y • root y ∈ Submodule.span ℝ (Set.range g) → key x < key y →
      sgn y • root y - sgn x • root x ∉ Submodule.span ℝ {δ} := by
    intro x y hx hy hxm hym hxy hk
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 hk
    have h0 : sgn y • root y - sgn x • root x = 0 :=
      TriangularBasis.eq_zero_of_apply_eq_zero htri' hdiag (Submodule.sub_mem _ hym hxm)
        fun j ↦ by simp [← hk, hg, h.apply_delta, hd j]
    refine hxy.ne (congrArg key (h.root_inj x y hx hy ?_))
    rw [sub_eq_zero] at h0
    rcases h.sgn_eq x hx with ex | ex <;> rcases h.sgn_eq y hy with ey | ey <;>
      simp only [ex, ey, one_smul, neg_smul, neg_inj] at h0
    · exact .inl h0
    · exact .inr (by rw [← h0, neg_neg])
    · exact .inr h0
    · exact .inl h0
  have hneg : ∀ i j, i < j → E (g i) (g j) ≤ 0 := fun i j hij ↦
    ((h.horizontal _ _ (ht i) (ht j) (hinc hij) (hd i) (hd j)).resolve_right
      (hpar _ _ (ht i) (ht j) (hgspan i) (hgspan j) (hinc hij))).1
  have hne : a ≠ 0 := fun h0 ↦ by
    have := h.apply_self s hs
    rcases h.sgn_eq s hs with e | e <;> simp [ha, e] at h0 <;> simp [h0] at this
  rintro (hlt | hgt)
  · have hpair := fun j ↦ (h.horizontal _ _ hs (ht j) (hlt j) hds (hd j)).resolve_right
      (hpar _ _ hs (ht j) hamem (hgspan j) (hlt j))
    exact hne (TriangularBasis.eq_zero_of_apply_le htri' hdiag hneg hamem
      (fun j ↦ (hpair j).1) fun j ↦ (hpair j).2)
  · have hpair := fun j ↦ (h.horizontal _ _ (ht j) hs (hgt j) (hd j) hds).resolve_right
      (hpar _ _ (ht j) hs (hgspan j) hamem (hgt j))
    refine hne (neg_eq_zero.1 (TriangularBasis.eq_zero_of_apply_le htri' hdiag hneg
      (Submodule.neg_mem _ hamem) (fun j ↦ ?_) fun j ↦ ?_))
    · simpa only [map_neg, LinearMap.neg_apply, neg_nonpos] using (hpair j).2
    · simpa only [map_neg, LinearMap.neg_apply, neg_nonneg] using (hpair j).1

/-- In an axial order no reflection below the product of an increasing reduced factorisation
precedes, or follows, all of its letters. -/
theorem IsAxialOrder.not_forall_mem_lt_or_gt (h : IsAxialOrder cs w E d δ root sgn key) {u : W}
    (hu : u ∈ reflectionInterval cs w) {l : List W} (hl : IsReducedFactorization cs u l)
    (hinc : (l.map key).Pairwise (· < ·)) {s : W} (hs : IsReflectionBelow cs u s) :
    ¬((∀ t ∈ l, key s < key t) ∨ ∀ t ∈ l, key t < key s) := by
  intro hext
  have hsw := hs.of_mem hu
  have ht : ∀ j : Fin l.length, IsReflectionBelow cs w (l.get j) := fun j ↦
    (hl.isReflectionBelow (l.get_mem j)).of_mem hu
  have hkey : ∀ i j : Fin l.length, i < j → key (l.get i) < key (l.get j) :=
    List.pairwise_iff_get.1 (List.pairwise_map.1 hinc)
  have htri : ∀ i j : Fin l.length, i < j → E (root (l.get j)) (root (l.get i)) = 0 :=
    List.pairwise_iff_get.1 (h.triangular u hu l hl)
  have hmem : root s ∈ Submodule.span ℝ (Set.range (root ∘ l.get)) := by
    refine Submodule.span_mono ?_ (h.mem_span u hu l hl s hs)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem hx
    exact ⟨j, rfl⟩
  have hne : root s ≠ 0 := fun h0 ↦ by simpa [h0] using h.apply_self s hsw
  have hdiag : ∀ j : Fin l.length, 0 < E (root (l.get j)) (root (l.get j)) := fun j ↦ by
    rw [h.apply_self _ (ht j)]; exact one_pos
  have key' : d (root s) = 0 ∧
      root s ∈ Submodule.span ℝ ((root ∘ l.get) '' {j | d (root (l.get j)) = 0}) := by
    rcases hext with hlt | hgt
    · exact TriangularBasis.mem_span_of_forall_lt (g := root ∘ l.get) htri hdiag
        (fun i j hij ↦ h.sign_mono _ _ (ht i) (ht j) (hkey i j hij))
        (fun i j hij hd ↦ (h.vertical _ _ (ht i) (ht j) (hkey i j hij) hd).1) hmem hne
        (fun j hd ↦ h.vertical _ _ hsw (ht j) (hlt _ (l.get_mem j)) hd)
        fun j ↦ h.sign_mono _ _ hsw (ht j) (hlt _ (l.get_mem j))
    · exact TriangularBasis.mem_span_of_forall_gt (g := root ∘ l.get) htri hdiag
        (fun i j hij ↦ h.sign_mono _ _ (ht i) (ht j) (hkey i j hij))
        (fun i j hij hd ↦ (h.vertical _ _ (ht i) (ht j) (hkey i j hij) hd).1) hmem hne
        (fun j hd ↦ h.vertical _ _ (ht j) hsw (hgt _ (l.get_mem j)) (mt And.symm hd))
        fun j ↦ h.sign_mono _ _ (ht j) hsw (hgt _ (l.get_mem j))
  refine h.not_forall_key_lt_or_gt
    (t := fun j : {j : Fin l.length // d (root (l.get j)) = 0} ↦ l.get j)
    (fun j ↦ ht j) (fun i j hij ↦ hkey i j hij) (fun i j hij ↦ htri i j hij) (fun j ↦ j.2) hsw
    key'.1 ?_ (hext.imp (fun hlt j ↦ hlt _ (l.get_mem _)) fun hgt j ↦ hgt _ (l.get_mem _))
  refine Submodule.span_mono ?_ key'.2
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨⟨j, hj⟩, rfl⟩

/-- An increasing reduced factorisation begins with the least reflection below its product. -/
theorem IsAxialOrder.key_first_le (h : IsAxialOrder cs w E d δ root sgn key) {u t : W}
    (hu : u ∈ reflectionInterval cs w) {l : List W} (hl : IsReducedFactorization cs u (t :: l))
    (hinc : ((t :: l).map key).Pairwise (· < ·)) {s : W} (hs : IsReflectionBelow cs u s) :
    key t ≤ key s := by
  refine not_lt.1 fun hlt ↦ h.not_forall_mem_lt_or_gt hu hl hinc hs (.inl fun x hx ↦ ?_)
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hlt
  · exact hlt.trans ((List.pairwise_cons.1 hinc).1 _ (List.mem_map_of_mem hx))

/-- An increasing reduced factorisation ends with the greatest reflection below its product. -/
theorem IsAxialOrder.key_le_last (h : IsAxialOrder cs w E d δ root sgn key) {u t : W}
    (hu : u ∈ reflectionInterval cs w) {l : List W}
    (hl : IsReducedFactorization cs u (l ++ [t]))
    (hinc : ((l ++ [t]).map key).Pairwise (· < ·)) {s : W} (hs : IsReflectionBelow cs u s) :
    key s ≤ key t := by
  refine not_lt.1 fun hlt ↦ h.not_forall_mem_lt_or_gt hu hl hinc hs (.inr fun x hx ↦ ?_)
  rcases List.mem_append.1 hx with hx | hx
  · rw [List.map_append, List.pairwise_append] at hinc
    exact (hinc.2.2 _ (List.mem_map_of_mem hx) (key t) (by simp)).trans hlt
  · rwa [List.mem_singleton.1 hx]

/-- An axial order with finitely many reflections before each positive one, after each negative
one and in the middle part shells the interval below `w`. -/
theorem IsAxialOrder.hasLeastFirst (h : IsAxialOrder cs w E d δ root sgn key)
    (hpos : ∀ t, IsReflectionBelow cs w t → 0 < d (root t) →
      {s | IsReflectionBelow cs w s ∧ key s ≤ key t}.Finite)
    (hzero : {s | IsReflectionBelow cs w s ∧ d (root s) = 0}.Finite)
    (hneg : ∀ t, IsReflectionBelow cs w t → d (root t) < 0 →
      {s | IsReflectionBelow cs w s ∧ key t ≤ key s}.Finite) :
    HasLeastFirst cs w key := by
  refine .of_least_or_greatest h.injOn (fun u hu hne ↦ ?_)
    fun u hu t l hl hinc s hs ↦ h.key_first_le hu hl hinc hs
  set S := {s | IsReflectionBelow cs u s} with hS
  have hSw : ∀ s ∈ S, IsReflectionBelow cs w s := fun s hs ↦ hs.of_mem hu
  by_cases hP : ∃ t ∈ S, 0 < d (root t)
  · obtain ⟨t, ht, htd⟩ := hP
    obtain ⟨m, ⟨hm, -⟩, hmin⟩ := Set.exists_min_image {s | s ∈ S ∧ key s ≤ key t} key
      ((hpos t (hSw t ht) htd).subset fun s hs ↦ ⟨hSw s hs.1, hs.2⟩) ⟨t, ht, le_rfl⟩
    refine .inl ⟨m, hm, fun s hs ↦ ?_⟩
    rcases le_or_gt (key s) (key t) with hst | hst
    · exact hmin s ⟨hs, hst⟩
    · exact (hmin t ⟨ht, le_rfl⟩).trans hst.le
  simp only [not_exists, not_and, not_lt] at hP
  by_cases hR : ∃ t ∈ S, d (root t) = 0
  · obtain ⟨t, ht, htd⟩ := hR
    obtain ⟨m, ⟨hm, hmd⟩, hmin⟩ := Set.exists_min_image {s | s ∈ S ∧ d (root s) = 0} key
      (hzero.subset fun s hs ↦ ⟨hSw s hs.1, hs.2⟩) ⟨t, ht, htd⟩
    refine .inl ⟨m, hm, fun s hs ↦ ?_⟩
    rcases (hP s hs).lt_or_eq with hsd | hsd
    · exact not_lt.1 fun hlt ↦
        absurd ((h.sign_mono s m (hSw s hs) (hSw m hm) hlt).2 hsd) (by simp [hmd])
    · exact hmin s ⟨hs, hsd⟩
  simp only [not_exists, not_and] at hR
  obtain ⟨_ | ⟨t, l⟩, hl⟩ := exists_isReducedFactorization cs u
  · exact absurd hl.prod_eq.symm hne
  obtain ⟨m, ⟨hm, -⟩, hmax⟩ := Set.exists_max_image {s | s ∈ S ∧ key t ≤ key s} key
    ((hneg t (hSw t hl.cons.1) ((hP t hl.cons.1).lt_of_ne (hR t hl.cons.1))).subset
      fun s hs ↦ ⟨hSw s hs.1, hs.2⟩) ⟨t, hl.cons.1, le_rfl⟩
  refine .inr ⟨m, hm, fun s hs ↦ ?_⟩
  rcases le_or_gt (key t) (key s) with hst | hst
  · exact hmax s ⟨hs, hst⟩
  · exact hst.le.trans (hmax t ⟨hl.cons.1, le_rfl⟩)

end GarsideBaxter
