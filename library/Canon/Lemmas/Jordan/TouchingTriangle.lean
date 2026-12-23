/-
A triangle in a cell whose corners are touched by the boundary of the cell and by two other cells.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.TouchingCurves
import Canon.Lemmas.Jordan.TouchingCrosscut

/-!
# Triangles with cells at their corners

In the cell of a Jordan curve `J` let three arcs form a triangle.  One corner lies on `J`, and two
closed Jordan domains outside of the triangle touch it in the other two corners.  All such pictures
with the same corner on `J` are carried onto each other by homeomorphisms of the plane which move no
point off the inside of `J`.

An arc from the corner on `J` through the triangle and on to another point of `J` cuts the picture
into two halves, each with a crosscut and one cell that touches it.

## Main definitions

* `Jordan.IsCutTriangle`: a triangle with cells at its corners, cut into two halves.

## Main results

* `Jordan.IsCutTriangle.exists_homeomorph`: two such pictures are alike.
-/

open Set Metric

namespace Jordan

/-- Let a crosscut `S ∪ C` of a Jordan curve be cut in the point `m`.  An arc `T` from its first
point to `m` on one side of it is a crosscut of this side. -/
theorem IsCut.isCut_side {J a b S C T : Set ℂ} {o t m : ℂ} (h : IsCut J a b (S ∪ C) o t)
    (hS : IsArc S o m) (hC : IsArc C m t) (hSC : S ∩ C = {m}) (hT : IsArc T o m)
    (hsub : T ⊆ inside (a ∪ (S ∪ C)) ∪ {o, m}) : IsCut (a ∪ (S ∪ C)) S (a ∪ C) T o m := by
  have hoC : o ∉ C := fun h => hS.ne (hSC.le ⟨hS.left_mem, h⟩)
  have htS : t ∉ S := fun h => hC.ne (hSC.le ⟨h, hC.right_mem⟩).symm
  have hi := h.left_inter_arc
  have haC : a ∩ C = {t} := by
    refine subset_antisymm (fun z hz => ?_)
      (singleton_subset_iff.2 ⟨h.left.right_mem, hC.right_mem⟩)
    exact (hi.le ⟨hz.1, Or.inr hz.2⟩).resolve_left fun e => hoC (e ▸ hz.2)
  refine ⟨h.isJordanCurve_left, hS, h.left.union hC.symm haC, ?_, ?_, hT, hsub⟩
  · rw [← union_assoc, union_comm S, union_assoc]
  · rw [inter_union_distrib_left, hSC, ← singleton_union]
    congr 1
    refine subset_antisymm (fun z hz => ?_)
      (singleton_subset_iff.2 ⟨hS.left_mem, h.left.left_mem⟩)
    exact (hi.le ⟨hz.2, Or.inl hz.1⟩).resolve_right fun e => htS (mem_singleton_iff.1 e ▸ hz.1)

/-- A triangle in the cell of a Jordan curve `J`, cut into two halves by a crosscut `S ∪ C` of `J`
from `o` to `t`.  The crosscut leaves the triangle in the point `m`.  In the half on the side of the
arc `a i` of `J` the sides of the triangle are `E i`, from `o` to the corner `x i`, and `F i`, from
there to `m`, and the curve `K i` touches them in the corner from outside. -/
structure IsCutTriangle (J : Set ℂ) (a E F K : Fin 2 → Set ℂ) (S C : Set ℂ) (o t m : ℂ)
    (x : Fin 2 → ℂ) : Prop where
  isCut : IsCut J (a 0) (a 1) (S ∪ C) o t
  left : IsArc S o m
  right : IsArc C m t
  inter_eq : S ∩ C = {m}
  edge : ∀ i, IsArc (E i) o (x i)
  half : ∀ i, IsArc (F i) (x i) m
  edge_inter : ∀ i, E i ∩ F i = {x i}
  subset : ∀ i, E i ∪ F i ⊆ inside (a i ∪ (S ∪ C)) ∪ {o, m}
  isJordanCurve : ∀ i, IsJordanCurve (K i)
  mem : ∀ i, x i ∈ K i
  curve_subset : ∀ i, K i ⊆ inside ((a i ∪ C) ∪ (E i ∪ F i)) ∪ {x i}

namespace IsCutTriangle

variable {J S C S' C' : Set ℂ} {a E F K E' F' K' : Fin 2 → Set ℂ} {o t m m' : ℂ} {x x' : Fin 2 → ℂ}

/-- The crosscut with its two sides. -/
theorem isCut_side (h : IsCutTriangle J a E F K S C o t m x) (i : Fin 2) :
    ∃ b, IsCut J (a i) b (S ∪ C) o t := by
  fin_cases i
  exacts [⟨_, h.isCut⟩, ⟨_, h.isCut.symm⟩]

/-- The two sides of the triangle in one half form a crosscut of it. -/
theorem isCut_half (h : IsCutTriangle J a E F K S C o t m x) (i : Fin 2) :
    IsCut (a i ∪ (S ∪ C)) S (a i ∪ C) (E i ∪ F i) o m := by
  obtain ⟨b, hb⟩ := h.isCut_side i
  exact hb.isCut_side h.left h.right h.inter_eq ((h.edge i).union (h.half i) (h.edge_inter i))
    (h.subset i)

/-- Each half lies in its part of the cell. -/
theorem subset_cell (h : IsCutTriangle J a E F K S C o t m x) (i : Fin 2) :
    E i ∪ F i ∪ K i ⊆ cell (a i ∪ (S ∪ C)) := by
  have hc := h.isCut_half i
  refine union_subset hc.arc_subset_cell fun z hz => hc.cell_right_subset ?_
  exact (h.curve_subset i hz).elim Or.inl fun e =>
    Or.inr (Or.inr (Or.inl (mem_singleton_iff.1 e ▸ (h.edge i).right_mem)))

/-- **Triangles with cells at their corners are alike**: a homeomorphism of the plane that moves no
point off the inside of the curve carries one picture onto the other. -/
theorem exists_homeomorph (h : IsCutTriangle J a E F K S C o t m x)
    (h' : IsCutTriangle J a E' F' K' S' C' o t m' x') :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside J → g z = z) ∧
      ∀ i, g '' E i = E' i ∧ g '' F i = F' i ∧ g '' K i = K' i := by
  obtain ⟨f, hf, hfS, hfC, hfm⟩ := h.isCut.exists_homeomorph_split h'.isCut h.left h.right
    h.inter_eq h'.left h'.right h'.inter_eq
  have hfJ : ∀ {z}, z ∈ J → f z = z := fun hz => hf _ fun hz' => hz'.1 hz
  have hfo : f o = o := hfJ h.isCut.left_mem
  have hfa : ∀ i, f '' a i = a i := fun i => by
    obtain ⟨b, hb⟩ := h.isCut_side i
    exact (image_congr fun z hz => hfJ (hb.left_subset hz)).trans (image_id' _)
  have hfx : ∀ i, IsArc (f '' E i) o (f (x i)) ∧ IsArc (f '' F i) (f (x i)) m' := fun i => by
    have h₁ := (h.edge i).image f.continuous.continuousOn f.injective.injOn
    have h₂ := (h.half i).image f.continuous.continuousOn f.injective.injOn
    rw [hfo] at h₁
    rw [hfm] at h₂
    exact ⟨h₁, h₂⟩
  have key : ∀ i, ∃ g : ℂ ≃ₜ ℂ, (∀ z, z ∉ inside (a i ∪ (S' ∪ C')) → g z = z) ∧
      g '' (f '' E i) = E' i ∧ g '' (f '' F i) = F' i ∧ g '' (f '' K i) = K' i := by
    intro i
    have hc := (h.isCut_half i).image f
    rw [image_union, image_union f S, image_union f (a i), image_union f (E i), hfa, hfS, hfC, hfo,
      hfm] at hc
    have hs := subset_inside_image f (h.curve_subset i)
    rw [image_union, image_union f (a i), image_union f (E i), hfa, hfC,
      image_singleton] at hs
    exact hc.exists_homeomorph_touching (h'.isCut_half i) (hfx i).1 (hfx i).2
      (by rw [← image_inter f.injective, h.edge_inter, image_singleton]) (h'.edge i) (h'.half i)
      (h'.edge_inter i) ((h.isJordanCurve i).image f) (h'.isJordanCurve i)
      (mem_image_of_mem f (h.mem i)) (h'.mem i) hs (h'.curve_subset i)
  choose g hg hgE hgF hgK using key
  have hcell : ∀ i, f '' E i ∪ f '' F i ∪ f '' K i ⊆ cell (a i ∪ (S' ∪ C')) := fun i => by
    have := image_mono (f := f) (h.subset_cell i)
    rwa [← cell_image, image_union, image_union, image_union f (a i), image_union f S, hfa, hfS,
      hfC] at this
  have hfix : ∀ i j, i ≠ j → ∀ {X : Set ℂ}, X ⊆ cell (a j ∪ (S' ∪ C')) → g i '' X = X := by
    intro i j hij X hX
    refine (image_congr fun z hz => hg i z fun hz' => ?_).trans (image_id' X)
    have hd : Disjoint (inside (a i ∪ (S' ∪ C'))) (cell (a j ∪ (S' ∪ C'))) := by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, h'.isCut.disjoint_inside_cell, h'.isCut.symm.disjoint_inside_cell,
        absurd rfl hij]
    exact disjoint_left.1 hd hz' (hX hz)
  have e₀ : ∀ {X : Set ℂ}, X ⊆ cell (a 1 ∪ (S' ∪ C')) → g 0 '' X = X := hfix 0 1 (by decide)
  have e₁ : ∀ {X : Set ℂ}, X ⊆ cell (a 0 ∪ (S' ∪ C')) → g 1 '' X = X := hfix 1 0 (by decide)
  obtain ⟨hE, hK⟩ := union_subset_iff.1 (hcell 1)
  obtain ⟨hE, hF⟩ := union_subset_iff.1 hE
  obtain ⟨hE', hK'⟩ := union_subset_iff.1 (h'.subset_cell 0)
  obtain ⟨hE', hF'⟩ := union_subset_iff.1 hE'
  have hcomp : ∀ X : Set ℂ, f.trans ((g 0).trans (g 1)) '' X = g 1 '' (g 0 '' (f '' X)) := by
    intro X
    rw [image_image, image_image]
    rfl
  refine ⟨f.trans ((g 0).trans (g 1)), fun z hz => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb⟩ := h'.isCut_side 0
    obtain ⟨b', hb'⟩ := h'.isCut_side 1
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hf z hz,
      hg 0 z fun h => hz (hb.inside_left_subset h), hg 1 z fun h => hz (hb'.inside_left_subset h)]
  · rw [hcomp, hcomp, hcomp, hgE, hgF, hgK, e₁ hE', e₁ hF', e₁ hK']
    exact ⟨rfl, rfl, rfl⟩
  · rw [hcomp, hcomp, hcomp, e₀ hE, e₀ hF, e₀ hK]
    exact ⟨hgE 1, hgF 1, hgK 1⟩

end IsCutTriangle

/-- The inside of a Jordan curve stays connected without a compact set which does not separate the
plane and meets the curve in a connected set. -/
theorem IsJordanCurve.isPreconnected_inside_diff {J K : Set ℂ} (hJ : IsJordanCurve J)
    (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) (hJK : IsPreconnected (J ∩ K)) :
    IsPreconnected (inside J \ K) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have h := mem_connectedComponentIn_union hJ.isCompact hK hJK
    (hJ.isConnected_inside.isPreconnected.subset_connectedComponentIn hx.1 inside_subset_compl hy.1)
    (hKc.subset_connectedComponentIn hx.2 subset_rfl hy.2)
  have hsub := connectedComponentIn_subset (J ∪ K)ᶜ x
  have hx' := mem_connectedComponentIn (F := (J ∪ K)ᶜ) (x := x)
    fun h => h.elim (fun h => hx.1.1 h) hx.2
  exact ⟨_, fun z hz => ⟨subset_inside_of_isPreconnected isPreconnected_connectedComponentIn
    (disjoint_left.2 fun w hw hwJ => hsub hw (Or.inl hwJ)) hx' hx.1 hz,
    fun hzK => hsub hz (Or.inr hzK)⟩, hx', h, isPreconnected_connectedComponentIn⟩

/-- A point `m` of a Jordan curve `K` inside the Jordan curve `J` is joined to a point `q` of `J` by
an arc off the cell of `K` and off a closed set `Q`, if these leave the inside of `J` connected. -/
theorem IsJordanCurve.exists_isArc_off {J K Q : Set ℂ} {m q : ℂ} (hJ : IsJordanCurve J)
    (hK : IsJordanCurve K) (hQ : IsClosed Q) (hc : IsPreconnected (inside J \ (cell K ∪ Q)))
    (hm : m ∈ K) (hmJ : m ∈ inside J) (hmQ : m ∉ Q) (hq : q ∈ J) (hqK : q ∉ cell K ∪ Q) :
    ∃ C, IsArc C m q ∧ C ⊆ inside J \ (cell K ∪ Q) ∪ {m, q} := by
  have hKQ : IsClosed (cell K ∪ Q) := hK.isCompact_cell.isClosed.union hQ
  refine exists_isArc_subset_union_pair (hJ.isOpen_inside.sdiff hKQ) hc (fun h => hmJ.1 (h ▸ hq))
    (fun h => h.2 (Or.inl (Or.inr hm))) ?_ ?_
  · obtain ⟨γ, hγ, hγi, rfl⟩ := hK
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hJ.isOpen_inside.sdiff hQ) m ⟨hmJ, hmQ⟩
    obtain ⟨x, hx, D, hD, hDs⟩ := exists_isArc_outside_of_mem_range hγ hγi hm hε
    have key : ∀ z ∈ D, z ∈ inside J \ (cell (range γ) ∪ Q) ∪ {m} := fun z hz =>
      (hDs hz).1.imp (fun h => ⟨(hb (hDs hz).2).1, fun h' => h'.elim
        (fun h' => disjoint_left.1 (disjoint_cell_outside _) h' h) (hb (hDs hz).2).2⟩) id
    exact ⟨x, (key x hD.left_mem).resolve_right fun h => hx.1 (mem_singleton_iff.1 h ▸ hm),
      D, hD, key⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hKQ.isOpen_compl q hqK
    obtain ⟨γ, hγ, hγi, rfl⟩ := hJ
    obtain ⟨x, hx, D, hD, hDs⟩ := exists_isArc_inside_of_mem_range hγ hγi hq hε
    exact ⟨x, ⟨hx, hb (hDs hD.left_mem).2⟩, D, hD, fun z hz =>
      (hDs hz).1.imp (fun h => ⟨h, hb (hDs hz).2⟩) id⟩

/-- Two compact sets which do not separate the plane and meet in a connected set do not separate it
together. -/
theorem isPreconnected_compl_union {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hc₁ : IsPreconnected K₁ᶜ) (hc₂ : IsPreconnected K₂ᶜ) (hi : IsPreconnected (K₁ ∩ K₂)) :
    IsPreconnected (K₁ ∪ K₂)ᶜ := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ⟨_, connectedComponentIn_subset _ x,
    mem_connectedComponentIn hx, mem_connectedComponentIn_union h₁ h₂ hi
      (hc₁.subset_connectedComponentIn (fun h => hx (Or.inl h)) subset_rfl fun h => hy (Or.inl h))
      (hc₂.subset_connectedComponentIn (fun h => hx (Or.inr h)) subset_rfl fun h => hy (Or.inr h)),
    isPreconnected_connectedComponentIn⟩

/-- Let the cell of `K` lie off a crosscut of a Jordan curve and touch an arc `T` as in
`Jordan.IsCut.isCut_side` in one point, from outside of the part between `T` and the crosscut.  Then
`K` lies in the rest of that side. -/
theorem IsCut.subset_of_touching {J a b S C T K : Set ℂ} {o t m x : ℂ}
    (h : IsCut J a b (S ∪ C) o t) (hT : IsCut (a ∪ (S ∪ C)) S (a ∪ C) T o m)
    (hK : IsJordanCurve K) (hx : x ∈ T) (hxo : x ≠ o) (hxm : x ≠ m) (hxK : x ∈ K)
    (hKJ : Disjoint (cell K) (J ∪ (S ∪ C))) (hKT : cell K ∩ T ⊆ {x})
    (hKS : Disjoint (inside K) (inside (S ∪ T))) : K ⊆ inside ((a ∪ C) ∪ T) ∪ {x} := by
  have hxi : x ∈ inside (a ∪ (S ∪ C)) := (hT.subset hx).resolve_right fun h => h.elim hxo hxm
  obtain ⟨z, hz, hzK⟩ : (inside (a ∪ (S ∪ C)) ∩ inside K).Nonempty := by
    refine mem_closure_iff.1 ?_ _ h.isJordanCurve_left.isOpen_inside hxi
    rw [hK.closure_inside]
    exact Or.inr hxK
  have hdK : ∀ {X : Set ℂ}, X ⊆ J ∪ (S ∪ C) → Disjoint (inside K) X := fun hX =>
    (hKJ.mono_left (inside_subset_cell K)).mono_right hX
  have h₁ : inside K ⊆ inside (a ∪ (S ∪ C)) :=
    subset_inside_of_isPreconnected hK.isConnected_inside.isPreconnected
      (hdK (union_subset_union_left _ h.left_subset)) hzK hz
  have h₂ : inside K ⊆ inside ((a ∪ C) ∪ T) := fun w hw => by
    have := h₁ hw
    rw [hT.inside_eq] at this
    rcases this with (h' | h') | h'
    · exact absurd h' (disjoint_left.1 hKS hw)
    · exact h'
    · exact absurd ((hKT ⟨Or.inl hw, h'.1⟩ : w = x) ▸ hxK) hw.1
  intro w hw
  have hw' : w ∈ cell ((a ∪ C) ∪ T) := by
    rw [hT.isJordanCurve_right.cell_eq_closure]
    refine closure_mono h₂ ?_
    rw [← hK.cell_eq_closure]
    exact Or.inr hw
  rcases hw' with h' | (h' | h') | h'
  · exact Or.inl h'
  · exact absurd (Or.inl (h.left_subset h')) (disjoint_left.1 hKJ (Or.inr hw))
  · exact absurd (Or.inr (Or.inr h')) (disjoint_left.1 hKJ (Or.inr hw))
  · exact Or.inr (hKT ⟨Or.inr hw, h'⟩)

/-- **A triangle with cells at its corners can be cut into two halves.**  Three arcs form a triangle
in the cell of a Jordan curve `J`, with one corner `o` on `J`, and two disjoint cells touch it from
outside in the other corners.  Then a crosscut of `J` from `o` to another given point `t` of `J`
cuts the picture into two halves. -/
theorem exists_isCutTriangle {J F : Set ℂ} {a E K : Fin 2 → Set ℂ} {o t : ℂ} {x : Fin 2 → ℂ}
    (hJ : IsJordanCurve J) (ha : ∀ i, IsArc (a i) o t) (hau : a 0 ∪ a 1 = J)
    (hai : a 0 ∩ a 1 = {o, t}) (hE : ∀ i, IsArc (E i) o (x i)) (hF : IsArc F (x 0) (x 1))
    (hEE : E 0 ∩ E 1 = {o}) (hEF : ∀ i, E i ∩ F = {x i}) (hT : E 0 ∪ E 1 ∪ F ⊆ inside J ∪ {o})
    (hK : ∀ i, IsJordanCurve (K i)) (hx : ∀ i, x i ∈ K i) (hKJ : ∀ i, cell (K i) ⊆ inside J)
    (hKK : Disjoint (cell (K 0)) (cell (K 1)))
    (hKT : ∀ i, cell (K i) ∩ cell (E 0 ∪ E 1 ∪ F) ⊆ {x i}) :
    ∃ (σ : Equiv.Perm (Fin 2)) (G : Fin 2 → Set ℂ) (S C : Set ℂ) (m : ℂ), G 0 ∪ G 1 = F ∧
      IsCutTriangle J a (E ∘ σ) (G ∘ σ) (K ∘ σ) S C o t m (x ∘ σ) := by
  obtain ⟨m, hm, hm₀, hm₁⟩ := hF.exists_mem_ne
  obtain ⟨G₀, G₁, hG₀, hG₁, rfl, hGi⟩ := hF.exists_split hm hm₀ hm₁
  set G : Fin 2 → Set ℂ := ![G₀, G₁] with hGdef
  have hG : ∀ i, IsArc (G i) (x i) m := Fin.forall_fin_two.2 ⟨hG₀, hG₁.symm⟩
  have hGF : ∀ i, G i ⊆ G₀ ∪ G₁ := Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩
  have hxm : ∀ i, x i ≠ m := fun i => (hG i).ne
  have hEG : ∀ i, E i ∩ G i = {x i} := fun i => subset_antisymm
    ((inter_subset_inter_right _ (hGF i)).trans (hEF i).le)
    (singleton_subset_iff.2 ⟨(hE i).right_mem, (hG i).left_mem⟩)
  have hA : ∀ i, IsArc (E i ∪ G i) o m := fun i => (hE i).union (hG i) (hEG i)
  have hTe : E 0 ∪ E 1 ∪ (G₀ ∪ G₁) = (E 0 ∪ G 0) ∪ (E 1 ∪ G 1) := union_union_union_comm ..
  have hAi : (E 0 ∪ G 0) ∩ (E 1 ∪ G 1) = {o, m} := by
    refine subset_antisymm ?_ (pair_subset ⟨(hA 0).left_mem, (hA 1).left_mem⟩
      ⟨(hA 0).right_mem, (hA 1).right_mem⟩)
    rintro z ⟨h₀ | h₀, h₁ | h₁⟩
    · exact Or.inl (hEE.le ⟨h₀, h₁⟩)
    · have hz : z = x 0 := (hEF 0).le ⟨h₀, hGF 1 h₁⟩
      exact absurd (hGi.le ⟨(hG 0).left_mem, hz ▸ h₁⟩) (hxm 0)
    · have hz : z = x 1 := (hEF 1).le ⟨h₁, hGF 0 h₀⟩
      exact absurd (hGi.le ⟨hz ▸ h₀, (hG 1).left_mem⟩) (hxm 1)
    · exact Or.inr (hGi.le ⟨h₀, h₁⟩)
  rw [hTe] at hT hKT
  set T := (E 0 ∪ G 0) ∪ (E 1 ∪ G 1) with hTdef
  have hTJ : IsJordanCurve T := (hA 0).isJordanCurve_union (hA 1).symm hAi
  have hAT : ∀ i, E i ∪ G i ⊆ T := Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩
  have hoJ : o ∈ J := hau ▸ Or.inl (ha 0).left_mem
  have htJ : t ∈ J := hau ▸ Or.inl (ha 0).right_mem
  have hot : o ≠ t := (ha 0).ne
  have hcT : cell T ⊆ inside J ∪ {o} := by
    have hsub : cell T ⊆ cell J := FurtherTheory.TameDisc.cell_subset_of_subset_cell hJ hTJ
      (hT.trans (union_subset_union_right _ (singleton_subset_iff.2 hoJ)))
    exact union_subset ((hJ.subset_inside_of_isOpen hTJ.isOpen_inside
      ((inside_subset_cell T).trans hsub)).trans subset_union_left) hT
  have hmT : ∀ i, m ∈ T ∧ x i ∈ T := fun i =>
    ⟨hAT i (hA i).right_mem, hAT i (Or.inl (hE i).right_mem)⟩
  have hmJ : m ∈ inside J := (hT (hmT 0).1).resolve_right fun h => (hA 0).ne h.symm
  have htT : t ∉ cell T := fun h => (hcT h).elim (fun h => h.1 htJ) fun h => hot h.symm
  have hmK : ∀ i, m ∉ cell (K i) := fun i h => hxm i (hKT i ⟨h, Or.inr (hmT i).1⟩).symm
  have htK : ∀ i, t ∉ cell (K i) := fun i h => (hKJ i h).1 htJ
  -- the arc through the triangle
  obtain ⟨S, hS, hST⟩ : ∃ S, IsArc S o m ∧ S ⊆ inside T ∪ {o, m} := by
    obtain ⟨γ, hγ, hγi, h⟩ := hTJ
    rw [← h]
    exact exists_isArc_crosscut_inside hγ hγi (h ▸ hAT 0 (hA 0).left_mem)
      (h ▸ hAT 0 (hA 0).right_mem) (hA 0).ne
  -- the arc from the triangle to the curve
  have hsing : ∀ {X : Set ℂ} {y : ℂ}, X ⊆ {y} → IsPreconnected X := fun h =>
    (subsingleton_singleton.anti h).isPreconnected
  have hout : ∀ {X : Set ℂ}, IsJordanCurve X → IsPreconnected (cell X)ᶜ := fun h => by
    rw [compl_cell]
    exact h.isConnected_outside.isPreconnected
  have hQ : IsCompact (cell (K 0) ∪ cell (K 1)) := (hK 0).isCompact_cell.union (hK 1).isCompact_cell
  have hQK : ∀ i, cell (K i) ⊆ cell (K 0) ∪ cell (K 1) :=
    Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩
  obtain ⟨C, hC, hCW⟩ : ∃ C, IsArc C m t ∧
      C ⊆ inside J \ (cell T ∪ (cell (K 0) ∪ cell (K 1))) ∪ {m, t} := by
    refine hJ.exists_isArc_off hTJ hQ.isClosed ?_ (hmT 0).1 hmJ (fun h => h.elim (hmK 0) (hmK 1))
      htJ fun h => h.elim htT fun h => h.elim (htK 0) (htK 1)
    refine hJ.isPreconnected_inside_diff (hTJ.isCompact_cell.union hQ) ?_ (hsing (y := o) ?_)
    · rw [← union_assoc]
      refine isPreconnected_compl_union (hTJ.isCompact_cell.union (hK 0).isCompact_cell)
        (hK 1).isCompact_cell (isPreconnected_compl_union hTJ.isCompact_cell (hK 0).isCompact_cell
          (hout hTJ) (hout (hK 0)) (hsing fun z hz => hKT 0 hz.symm)) (hout (hK 1))
        (hsing (y := x 1) ?_)
      rintro z ⟨h | h, h'⟩
      exacts [hKT 1 ⟨h', h⟩, absurd h' (disjoint_left.1 hKK h)]
    · rintro z ⟨h, h' | h' | h'⟩
      exacts [(hcT h').resolve_left fun h'' => h''.1 h, absurd h (hKJ 0 h').1,
        absurd h (hKJ 1 h').1]
  -- together they form a crosscut
  have hCT : ∀ z ∈ C, z ∈ cell T → z = m := fun z hz hzT => by
    rcases hCW hz with h | h | h
    exacts [absurd (Or.inl hzT) h.2, h, absurd (mem_singleton_iff.1 h ▸ hzT) htT]
  have hScT : S ⊆ cell T := fun z hz => (hST hz).imp id fun h =>
    h.elim (fun e => e ▸ hAT 0 (hA 0).left_mem) fun e => mem_singleton_iff.1 e ▸ (hmT 0).1
  have hSC : S ∩ C = {m} := subset_antisymm (fun z hz => hCT z hz.2 (hScT hz.1))
    (singleton_subset_iff.2 ⟨hS.right_mem, hC.left_mem⟩)
  have hcut : IsCut J (a 0) (a 1) (S ∪ C) o t := by
    refine ⟨hJ, ha 0, ha 1, hau, hai, hS.union hC hSC, ?_⟩
    rintro z (hz | hz)
    · exact (hcT (hScT hz)).imp id fun h => Or.inl h
    · rcases hCW hz with h | h | h
      exacts [Or.inl h.1, Or.inl (mem_singleton_iff.1 h ▸ hmJ), Or.inr (Or.inr h)]
  -- each half of the triangle lies on one side of it
  have hSTi : ∀ z ∈ S, z ∈ T → z = o ∨ z = m := fun z hz hzT =>
    (hST hz).resolve_left fun h => h.1 hzT
  have hside : ∀ i, E i ∪ G i ⊆ inside (a 0 ∪ (S ∪ C)) ∪ {o, m} ∨
      E i ∪ G i ⊆ inside (a 1 ∪ (S ∪ C)) ∪ {o, m} := by
    intro i
    have hsub : (E i ∪ G i) \ {o, m} ⊆ inside (a 0 ∪ (S ∪ C)) ∪ inside (a 1 ∪ (S ∪ C)) := by
      rintro z ⟨hz, hzn⟩
      have hzT := hAT i hz
      have hzJ : z ∈ inside J := (hT hzT).resolve_right fun h => hzn (Or.inl h)
      rw [hcut.inside_eq] at hzJ
      refine hzJ.resolve_right fun h => hzn ?_
      exact h.1.elim (fun h => hSTi z h hzT) fun h => Or.inr (hCT z h (Or.inr hzT))
    refine ((hA i).isPreconnected_diff.subset_or_subset hcut.isJordanCurve_left.isOpen_inside
      hcut.isJordanCurve_right.isOpen_inside hcut.disjoint_inside hsub).imp ?_ ?_ <;>
    · intro h z hz
      by_cases hzn : z ∈ ({o, m} : Set ℂ)
      exacts [Or.inr hzn, Or.inl (h ⟨hz, hzn⟩)]
  -- not both on the same side
  have hnot : ∀ b : Set ℂ, IsJordanCurve (b ∪ (S ∪ C)) →
      ¬∀ i, E i ∪ G i ⊆ inside (b ∪ (S ∪ C)) ∪ {o, m} := by
    intro b hb h
    have hi : ∀ i, E i ∪ G i ⊆ cell (b ∪ (S ∪ C)) := fun i z hz => (h i hz).imp id fun h =>
      Or.inr (Or.inl (pair_subset hS.left_mem hS.right_mem h))
    have hins : inside T ⊆ inside (b ∪ (S ∪ C)) := hb.subset_inside_of_isOpen hTJ.isOpen_inside
      ((inside_subset_cell T).trans (FurtherTheory.TameDisc.cell_subset_of_subset_cell hb hTJ
        (union_subset (hi 0) (hi 1))))
    obtain ⟨s, hs, hso, hsm⟩ := hS.exists_mem_ne
    exact (hins ((hST hs).resolve_right fun h => h.elim hso hsm)).1 (Or.inr (Or.inl hs))
  -- so the crosscut separates them
  have main : ∀ σ : Equiv.Perm (Fin 2),
      (∀ i, E (σ i) ∪ G (σ i) ⊆ inside (a i ∪ (S ∪ C)) ∪ {o, m}) →
        IsCutTriangle J a (E ∘ σ) (G ∘ σ) (K ∘ σ) S C o t m (x ∘ σ) := by
    intro σ hσ
    refine ⟨hcut, hS, hC, hSC, fun i => hE _, fun i => hG _, fun i => hEG _, hσ, fun i => hK _,
      fun i => hx _, fun i => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b, IsCut J (a i) b (S ∪ C) o t := by
      fin_cases i
      exacts [⟨_, hcut⟩, ⟨_, hcut.symm⟩]
    set j := σ i
    have hxS : x j ∉ S := fun h => (hSTi _ h (hmT j).2).elim (fun e => (hE j).ne e.symm) (hxm j)
    refine hb.subset_of_touching (hb.isCut_side hS hC hSC (hA j) (hσ i)) (hK j)
      (Or.inl (hE j).right_mem) (hE j).ne.symm (hxm j) (hx j) (disjoint_left.2 ?_)
      (fun z hz => hKT j ⟨hz.1, Or.inr (hAT j hz.2)⟩) (disjoint_left.2 ?_)
    · rintro z hz (h | h | h)
      · exact (hKJ j hz).1 h
      · exact hxS ((hKT j ⟨hz, hScT h⟩ : z = x j) ▸ h)
      · rcases hCW h with h | h | h
        exacts [h.2 (Or.inr (hQK j hz)), hmK j (h ▸ hz), htK j (mem_singleton_iff.1 h ▸ hz)]
    · intro z hz hz'
      obtain ⟨b', hb'⟩ : ∃ b', IsCut T (E j ∪ G j) b' S o m := by
        have h : IsCut T (E 0 ∪ G 0) (E 1 ∪ G 1) S o m := ⟨hTJ, hA 0, hA 1, rfl, hAi, hS, hST⟩
        clear_value j
        fin_cases j
        exacts [⟨_, h⟩, ⟨_, h.symm⟩]
      have hzT := hb'.inside_left_subset (union_comm S _ ▸ hz')
      exact hz.1 ((hKT j ⟨Or.inl hz, Or.inl hzT⟩ : z = x j) ▸ hx j)
  rcases hside 0 with h₀ | h₀ <;> rcases hside 1 with h₁ | h₁
  · exact absurd (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (hnot _ hcut.isJordanCurve_left)
  · exact ⟨1, G, S, C, m, rfl, main 1 (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)⟩
  · exact ⟨Equiv.swap 0 1, G, S, C, m, rfl, main _ (Fin.forall_fin_two.2 ⟨by simpa using h₁,
      by simpa using h₀⟩)⟩
  · exact absurd (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) (hnot _ hcut.isJordanCurve_right)

end Jordan
