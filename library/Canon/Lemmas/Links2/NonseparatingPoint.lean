/-
Points that do not separate their small neighbourhoods, and quotient maps.
-/
import Mathlib.Logic.Relation
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Points that do not separate their small neighbourhoods

A point of a surface does not separate its small neighbourhoods, while the point in which two
spheres touch does.  This distinguishes the quotients in which points have been identified along
arcs from those in which single points have been identified further.

## Main definition

* `Published2.IsNonseparating x`: the point `x` does not separate its small neighbourhoods.

## Main results

* `Published2.IsNonseparating.of_isQuotientMap`: the image of points that do not separate, when they
  are identified along arcs.
* `Published2.eqvGen_of_isNonseparating`: points with the same image, which does not separate, are
  identified along arcs.
-/

open Filter Function Set Topology

namespace Published2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The point `x` **does not separate its small neighbourhoods**: if two disjoint open sets cover a
punctured neighbourhood of `x`, then one of them is a punctured neighbourhood of `x`. -/
def IsNonseparating (x : X) : Prop :=
  ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V → U ∪ V ∈ 𝓝[≠] x → U ∈ 𝓝[≠] x ∨ V ∈ 𝓝[≠] x

/-- A point does not separate its small neighbourhoods if these can be chosen such that they stay
connected without the point. -/
theorem IsNonseparating.of_isPreconnected {x : X}
    (h : ∀ N ∈ 𝓝 x, ∃ C ⊆ N, C ∈ 𝓝 x ∧ IsPreconnected (C \ {x})) : IsNonseparating x := by
  intro U V hU hV hUV hx
  obtain ⟨C, hCN, hC, hpre⟩ := h _ (insert_mem_nhds_iff.2 hx)
  have hC' : C \ {x} ∈ 𝓝[≠] x := inter_mem (nhdsWithin_le_nhds hC) self_mem_nhdsWithin
  exact (hpre.subset_or_subset hU hV hUV fun y hy => (hCN hy.1).resolve_left hy.2).imp
    (mem_of_superset hC') (mem_of_superset hC')

/-- The image of points that do not separate their small neighbourhoods, under a quotient map whose
fibre over it is finite, does not separate its small neighbourhoods either, if any two points of the
fibre are joined by a chain of points such that there are points with the same image arbitrarily
near to any two consecutive ones. -/
theorem IsNonseparating.of_isQuotientMap [T1Space Y] {f : Y → X} (hf : IsQuotientMap f) {x : X}
    (hfin : (f ⁻¹' {x}).Finite) (hns : ∀ y, f y = x → IsNonseparating y) {R : Y → Y → Prop}
    (hR : ∀ y y', R y y' → f y = f y') (hx : ∀ y y', f y = x → f y' = x → Relation.EqvGen R y y')
    (hnear : ∀ y y', R y y' → ∀ N ∈ 𝓝[≠] y, ∀ N' ∈ 𝓝[≠] y', ∃ z ∈ N, ∃ z' ∈ N', f z = f z') :
    IsNonseparating x := by
  intro U V hU hV hUV hxUV
  -- near every point of the fibre one of the two sets is met
  have hor : ∀ y, f y = x → f ⁻¹' U ∈ 𝓝[≠] y ∨ f ⁻¹' V ∈ 𝓝[≠] y := by
    rintro y rfl
    refine hns y rfl _ _ (hU.preimage hf.continuous) (hV.preimage hf.continuous)
      (hUV.preimage f) ?_
    have h1 : f ⁻¹' insert (f y) (U ∪ V) ∈ 𝓝 y :=
      hf.continuous.continuousAt.preimage_mem_nhds (insert_mem_nhds_iff.2 hxUV)
    have h2 : (f ⁻¹' {f y} \ {y})ᶜ ∈ 𝓝 y :=
      (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
      with z hz1 hz2 hz3
    exact hz1.resolve_left fun h => hz2 ⟨h, hz3⟩
  have hnot : ∀ y y', R y y' → ∀ A B : Set X, Disjoint A B → f ⁻¹' A ∈ 𝓝[≠] y →
      f ⁻¹' B ∉ 𝓝[≠] y' := by
    intro y y' h A B hAB hA hB
    obtain ⟨z, hz, z', hz', he⟩ := hnear y y' h _ hA _ hB
    exact Set.disjoint_left.1 hAB hz (show f z ∈ B from he ▸ hz')
  -- and it is the same one near all of them
  have hiff : ∀ y y', Relation.EqvGen R y y' →
      f y = f y' ∧ (f y = x → (f ⁻¹' U ∈ 𝓝[≠] y ↔ f ⁻¹' U ∈ 𝓝[≠] y')) := by
    intro y y' h
    induction h with
    | rel y y' h =>
      refine ⟨hR y y' h, fun hy => ⟨fun hU' => ?_, fun hU' => ?_⟩⟩
      · exact (hor y' ((hR y y' h).symm.trans hy)).resolve_right (hnot y y' h U V hUV hU')
      · exact (hor y hy).resolve_right fun hV' => hnot y y' h V U hUV.symm hV' hU'
    | refl y => exact ⟨rfl, fun _ => Iff.rfl⟩
    | symm y y' _ ih => exact ⟨ih.1.symm, fun hy => (ih.2 (ih.1.trans hy)).symm⟩
    | trans y y' y'' _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hy => (ih.2 hy).trans (ih'.2 (ih.1.symm.trans hy))⟩
  have hopen : ∀ A : Set X, IsOpen A → (∀ y, f y = x → f ⁻¹' A ∈ 𝓝[≠] y) → A ∈ 𝓝[≠] x := by
    intro A hA h
    refine insert_mem_nhds_iff.1 (IsOpen.mem_nhds ?_ (mem_insert x A))
    rw [← hf.isOpen_preimage, isOpen_iff_mem_nhds]
    rintro y (hy | hy)
    · refine mem_of_superset (insert_mem_nhds_iff.2 (h y hy)) ?_
      rintro z (rfl | hz)
      · exact Or.inl hy
      · exact Or.inr hz
    · exact mem_of_superset ((hA.preimage hf.continuous).mem_nhds hy) fun z hz => Or.inr hz
  obtain ⟨y₀, hy₀⟩ := hf.surjective x
  by_cases h0 : f ⁻¹' U ∈ 𝓝[≠] y₀
  · exact Or.inl (hopen U hU fun y hy => ((hiff y₀ y (hx _ _ hy₀ hy)).2 hy₀).1 h0)
  · exact Or.inr (hopen V hV fun y hy =>
      (hor y hy).resolve_left fun h => h0 (((hiff y₀ y (hx _ _ hy₀ hy)).2 hy₀).2 h))

/-- Let the points with the same image under a closed map be those that are related by a closed
relation `R`, except that points of a finite set `C` may be identified further.  If the image of a
point `c` of `C` does not separate its small neighbourhoods, then the points of `C` with this image
are joined to `c` by `R`. -/
theorem eqvGen_of_isNonseparating [T2Space Y] [∀ y : Y, (𝓝[≠] y).NeBot] {f : Y → X}
    (hf : Continuous f) (hcl : IsClosedMap f) (hs : Surjective f) {R : Y → Y → Prop}
    (hR : IsClosed {p : Y × Y | R p.1 p.2}) {C : Set Y} (hC : C.Finite)
    (hRf : ∀ y y', R y y' → f y = f y') (hRC : ∀ y y', R y y' → y ∈ C → y' ∈ C)
    (h : ∀ y y', f y = f y' → y = y' ∨ R y y' ∨ y ∈ C ∧ y' ∈ C) {c c' : Y} (hc : c ∈ C)
    (hc' : c' ∈ C) (hcc : f c = f c') (hx : IsNonseparating (f c)) : Relation.EqvGen R c c' := by
  by_contra hne
  have hfR : ∀ y y', Relation.EqvGen R y y' → f y = f y' := fun y y' hy =>
    (Setoid.ker f).iseqv.eqvGen_iff.1 (hy.mono hRf)
  have hfC : ∀ y, f y = f c → y ∈ C := fun y hy => by
    rcases h c y hy.symm with rfl | h | h
    · exact hc
    · exact hRC c y h hc
    · exact h.2
  -- the points joined to `c`, and the others with the same image
  set A : Set Y := {y | y ∈ C ∧ Relation.EqvGen R c y}
  set B : Set Y := {y | y ∈ C ∧ f y = f c ∧ ¬ Relation.EqvGen R c y}
  have hK : IsOpen {p : Y × Y | p.1 = p.2 ∨ R p.1 p.2}ᶜ :=
    (isClosed_diagonal.union hR).isOpen_compl
  obtain ⟨u, v, hu, hv, hAu, hBv, huv⟩ := generalized_tube_lemma (s := A) (t := B)
    (hC.subset fun y hy => hy.1).isCompact (hC.subset fun y hy => hy.1).isCompact hK (by
      rintro ⟨y, y'⟩ ⟨hy, hy'⟩ (hyy | hyy)
      · exact hy'.2.2 ((show y = y' from hyy) ▸ hy.2)
      · exact hy'.2.2 (hy.2.trans _ _ _ (.rel _ _ hyy)))
  have hD : IsClosed (C \ (A ∪ B)) := (hC.subset sdiff_subset).isClosed
  set u' : Set Y := u \ (C \ (A ∪ B))
  set v' : Set Y := v \ (C \ (A ∪ B))
  have hu' : IsOpen u' := hu.sdiff hD
  have hv' : IsOpen v' := hv.sdiff hD
  have huv' : ∀ y ∈ u', ∀ y' ∈ v', y ≠ y' ∧ ¬ R y y' := fun y hy y' hy' =>
    not_or.1 (huv (mk_mem_prod hy.1 hy'.1))
  have hcA : c ∈ A := ⟨hc, .refl c⟩
  have hcB : c' ∈ B := ⟨hc', hcc.symm, hne⟩
  have hcu : c ∈ u' := ⟨hAu hcA, fun h => h.2 (Or.inl hcA)⟩
  have hcv : c' ∈ v' := ⟨hBv hcB, fun h => h.2 (Or.inr hcB)⟩
  have hAB : ∀ y ∈ C, y ∈ u' ∪ v' → f y = f c := by
    rintro y hy (hy' | hy') <;>
      exact (of_not_not fun h => hy'.2 ⟨hy, h⟩ : y ∈ A ∪ B).elim (fun h => (hfR c y h.2).symm)
        fun h => h.2.1
  have hker : ∀ w : Set Y, IsOpen w → IsOpen (f '' wᶜ)ᶜ := fun w hw =>
    (hcl _ hw.isClosed_compl).isOpen_compl
  have hmem : ∀ (w : Set Y) (y : Y), f y ∈ (f '' wᶜ)ᶜ → y ∈ w := fun w y hy =>
    by_contra fun h => hy ⟨y, h, rfl⟩
  have hC' : ∀ y : Y, C ∉ 𝓝 y := fun y hy => infinite_of_mem_nhds y hy hC
  have hdisj : Disjoint (f '' u'ᶜ)ᶜ (f '' v'ᶜ)ᶜ := by
    refine Set.disjoint_left.2 fun x hxu hxv => ?_
    obtain ⟨y, rfl⟩ := hs x
    exact (huv' y (hmem u' y hxu) y (hmem v' y hxv)).1 rfl
  have hcover : (f '' u'ᶜ)ᶜ ∪ (f '' v'ᶜ)ᶜ ∈ 𝓝[≠] (f c) := by
    have hW : (f '' (u' ∪ v')ᶜ)ᶜ ∈ 𝓝 (f c) := (hker _ (hu'.union hv')).mem_nhds (by
      rintro ⟨y, hy, hyc⟩
      refine hy ?_
      by_cases hyA : Relation.EqvGen R c y
      · have hyA' : y ∈ A := ⟨hfC y hyc, hyA⟩
        exact Or.inl ⟨hAu hyA', fun h => h.2 (Or.inl hyA')⟩
      · have hyB' : y ∈ B := ⟨hfC y hyc, hyc, hyA⟩
        exact Or.inr ⟨hBv hyB', fun h => h.2 (Or.inr hyB')⟩)
    filter_upwards [nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with x hxW hxc
    by_contra hxn
    obtain ⟨hxu, hxv⟩ := not_or.1 hxn
    obtain ⟨y, hyu, rfl⟩ := of_not_not hxu
    obtain ⟨y', hyv, hyy⟩ := of_not_not hxv
    have hy : y ∈ v' := (hmem _ y hxW).resolve_left hyu
    have hy' : y' ∈ u' := (hmem _ y' (hyy ▸ hxW)).resolve_right hyv
    rcases h y' y hyy with h2 | h2 | h2
    · exact (huv' y' hy' y hy).1 h2
    · exact (huv' y' hy' y hy).2 h2
    · exact hxc (hAB y h2.2 (Or.inr hy))
  rcases hx _ _ (hker u' hu') (hker v' hv') hdisj hcover with h1 | h1
  · refine hC' c' (mem_of_superset (inter_mem (hf.continuousAt.preimage_mem_nhds
      (hcc ▸ insert_mem_nhds_iff.2 h1)) (hv'.mem_nhds hcv)) ?_)
    rintro y ⟨hy | hy, hyv⟩
    · exact hfC y (hy.trans hcc.symm)
    · exact absurd rfl (huv' y (hmem u' y hy) y hyv).1
  · refine hC' c (mem_of_superset (inter_mem (hf.continuousAt.preimage_mem_nhds
      (insert_mem_nhds_iff.2 h1)) (hu'.mem_nhds hcu)) ?_)
    rintro y ⟨hy | hy, hyu⟩
    · exact hfC y hy
    · exact absurd rfl (huv' y hyu y (hmem v' y hy)).1

end Published2
