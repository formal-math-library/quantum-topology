/-
Drawings of spheres without walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.FurtherTheory.RTDefect.Puncture

/-!
# The order of the marks

Two drawings of a sphere without walls have the same lines in their rows, in any order.  The
braiding carries the product of their objects in one order to that in the other.

## Main results

* `FurtherNotions.RTDefect.nonempty_iso_of_perm`: products of the same objects in any order.
* `FurtherNotions.RTDefect.nonempty_iso_rows`: the rows of two drawings of one class of spheres.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

section Order

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- The product of a sequence of objects is that of the list of these objects. -/
theorem nonempty_iso_ofFn : ∀ {n : ℕ} (X : Fin n → B),
    Nonempty (orderedTensor X ≅ orderedTensor (List.ofFn X).get)
  | 0, _ => ⟨Iso.refl _⟩
  | n + 1, X => by
    rw [List.ofFn_succ]
    exact (nonempty_iso_ofFn fun i => X i.succ).map (whiskerLeftIso (X 0))

/-- The products of the same objects in any order are isomorphic. -/
theorem nonempty_iso_of_perm [BraidedCategory B] {l l' : List B} (h : l.Perm l') :
    Nonempty (orderedTensor l.get ≅ orderedTensor l'.get) := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons X _ ih => exact ih.map (whiskerLeftIso X)
  | swap X Y l => exact ⟨(α_ Y X _).symm ≪≫ whiskerRightIso (β_ Y X) _ ≪≫ α_ X Y _⟩
  | trans _ _ h h' => exact ⟨h.some ≪≫ h'.some⟩

end Order

/-- Equivalent complexes have the same labels. -/
theorem exists_label_of_equivalent {n c : ℕ} {L : Fin (n + 1) → Type u}
    {S T : StratifiedComplex L c} (h : Equivalent S T) {x : Σ i, L i}
    (hx : ∃ s, S.label s = some x) :
    ∃ s, T.label s = some x := by
  obtain ⟨e⟩ := h
  obtain ⟨s, hs⟩ := hx
  obtain ⟨y, hy⟩ := exists_support_eq (P := S) (s := s) (mem_faces.2 (by rw [hs]; rfl))
  exact ⟨_, (e.labelAt_eq y).trans (congrArg S.label hy |>.trans hs)⟩

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- Rows with the same lines in any order have isomorphic products. -/
theorem nonempty_iso_rows {R : Finset ι} {S T : StratifiedComplex (HigherLabel P E) 1}
    {m m' : List ℕ} {φ : ℕ → ℕ} (h : (m.map φ).Perm m')
    (hφ : ∀ v ∈ m, T.label {φ v} = S.label {v}) {X : Fin m.length → StrandLabel P E R}
    {Y : Fin m'.length → StrandLabel P E R}
    (hX : ∀ i, ∃ x, X i = .inl x ∧ S.label {m[i]} = some ⟨1, x.1⟩)
    (hY : ∀ i, ∃ x, Y i = .inl x ∧ T.label {m'[i]} = some ⟨1, x.1⟩) :
    Nonempty (orderedTensor (fun i => (X i).obj) ≅ orderedTensor fun i => (Y i).obj) := by
  classical
  let F (v : ℕ) : (regionProduct E R).carrier :=
    if h : ∃ x : {x : LineLabel P E // loopRegions x.region ⊆ R}, T.label {v} = some ⟨1, x.1⟩ then
      StrandLabel.obj (.inl h.choose) else 𝟙_ _
  have hF {v : ℕ} {Z : StrandLabel P E R}
      (h : ∃ x, Z = .inl x ∧ T.label {v} = some ⟨1, x.1⟩) :
      Z.obj = F v := by
    obtain ⟨x, rfl, hx⟩ := h
    have h : ∃ x : {x : LineLabel P E // loopRegions x.region ⊆ R}, T.label {v} = some ⟨1, x.1⟩ :=
      ⟨x, hx⟩
    have e : x = h.choose := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj
      (hx.symm.trans h.choose_spec))).2)
    exact (congrArg (fun x => StrandLabel.obj (.inl x)) e).trans
      (show F v = _ from dif_pos h).symm
  have h₁ : List.ofFn (fun i => (X i).obj) = (m.map φ).map F :=
    List.ext_getElem (by simp) fun i h _ => by
      obtain ⟨x, hx, hx'⟩ := hX ⟨i, by simpa using h⟩
      simpa using hF ⟨x, hx, (hφ _ (List.getElem_mem _)).trans hx'⟩
  have h₂ : List.ofFn (fun i => (Y i).obj) = m'.map F :=
    List.ext_getElem (by simp) fun i h _ => by
      simpa using hF (hY ⟨i, by simpa using h⟩)
  obtain ⟨e⟩ := nonempty_iso_ofFn fun i => (X i).obj
  obtain ⟨e'⟩ := nonempty_iso_ofFn fun i => (Y i).obj
  obtain ⟨t⟩ := nonempty_iso_of_perm (h₁ ▸ h₂ ▸ h.map F)
  exact ⟨e ≪≫ t ≪≫ e'.symm⟩

/-- On a sphere without walls there is a line at every mark. -/
theorem exists_line (d : SphereDrawing P E) (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) (b : Bool)
    (i : Fin (d.marks b).length) :
    ∃ x, d.strand b i = .inl x ∧ d.sphere.label {(d.marks b)[i]} = some ⟨1, x.1⟩ ∧
      d.sphere.orient {(d.marks b)[i]} = if b then 1 else -1 := by
  have h := (d.isPuncture b i).label_point
  match hX : d.strand b i, h with
  | .inl x, h => exact ⟨x, rfl, h⟩
  | .inr w, h => exact (hd _ _ h.1).elim

variable {d d' : SphereDrawing P E}

/-- For a sphere without walls the morphisms between the rows do not depend on the order of the
marks. -/
theorem nonempty_linearEquiv_of_class_eq (h : Class.mk d.sphere = Class.mk d'.sphere)
    (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) :
    Nonempty ((orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)) ≃ₗ[k]
      (orderedTensor (d'.obj false) ⟶ orderedTensor (d'.obj true))) := by
  classical
  have he := class_mk_eq_mk_iff.1 h
  have he' := class_mk_eq_mk_iff.1 h.symm
  have hd' (s w) : d'.sphere.label s ≠ some ⟨2, w⟩ := fun h => by
    obtain ⟨t, ht⟩ := exists_label_of_equivalent he' ⟨s, h⟩
    exact hd t w ht
  have hR : d.regions = d'.regions := Finset.ext fun i => (d.mem_regions i).trans
    (Iff.trans ⟨exists_label_of_equivalent he, exists_label_of_equivalent he'⟩
      (d'.mem_regions i).symm)
  obtain ⟨e⟩ := he
  choose f h₁ h₂ h₃ h₄ using fun x : LineLabel P E =>
    e.exists_point_map (x := (⟨1, x⟩ : Σ i, HigherLabel P E i)) rfl
  let φ (v : ℕ) : ℕ := if h : ∃ x, d.sphere.label {v} = some ⟨1, x⟩ then f h.choose v else v
  have hφ {v : ℕ} {x : LineLabel P E} (hx : d.sphere.label {v} = some ⟨1, x⟩) : φ v = f x v := by
    have h : ∃ x, d.sphere.label {v} = some ⟨1, x⟩ := ⟨x, hx⟩
    have e : x = h.choose := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj
      (hx.symm.trans h.choose_spec))).2
    exact (show φ v = _ from dif_pos h).trans (congrArg (f · v) e).symm
  have hn (d : SphereDrawing P E) (b : Bool) : (d.marks b).Nodup := by
    have h := List.nodup_append.1 d.nodup_marks
    cases b
    exacts [h.1, h.2.1]
  have hm (d : SphereDrawing P E) {b : Bool} {v : ℕ} {x : LineLabel P E}
      (hx : d.sphere.label {v} = some ⟨1, x⟩) (ho : d.sphere.orient {v} = if b then 1 else -1) :
      v ∈ d.marks b := by
    have h := d.mem_marks v x hx
    rw [ho] at h
    cases b <;> exact h
  have hp (b : Bool) : ((d.marks b).map φ).Perm (d'.marks b) := by
    refine (List.perm_ext_iff_of_nodup ((hn d b).map_on fun v hv v' hv' h => ?_) (hn d' b)).2
      fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hv'
      obtain ⟨x, -, hx, -⟩ := exists_line d hd b ⟨i, hi⟩
      obtain ⟨x', -, hx', -⟩ := exists_line d hd b ⟨i', hi'⟩
      have h := (hφ hx).symm.trans (h.trans (hφ hx'))
      have e : x.1 = x'.1 := eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj
        ((h₁ x _ hx).symm.trans (h ▸ h₁ x' _ hx')))).2
      exact h₂ x _ _ hx (e ▸ hx') (h.trans (by rw [e]))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      obtain ⟨x, -, hx, ho⟩ := exists_line d hd b ⟨i, hi⟩
      exact hm d' (hφ hx ▸ h₁ x _ hx) ((hφ hx ▸ h₄ x _ hx).trans ho)
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hw
      obtain ⟨x, -, hx, ho⟩ := exists_line d' hd' b ⟨i, hi⟩
      obtain ⟨v, hv, hv'⟩ := h₃ x _ hx
      exact List.mem_map.2 ⟨v, hm d hv ((h₄ x v hv).symm.trans (hv' ▸ ho)), (hφ hv).trans hv'⟩
  have key {R R' : Finset ι} (hR : R = R') {X : ∀ b, Fin (d.marks b).length → StrandLabel P E R}
      {Y : ∀ b, Fin (d'.marks b).length → StrandLabel P E R'}
      (hX : ∀ b i, ∃ x, X b i = .inl x ∧ d.sphere.label {(d.marks b)[i]} = some ⟨1, x.1⟩)
      (hY : ∀ b i, ∃ x, Y b i = .inl x ∧ d'.sphere.label {(d'.marks b)[i]} = some ⟨1, x.1⟩) :
      Nonempty ((orderedTensor (fun i => (X false i).obj) ⟶
        orderedTensor fun i => (X true i).obj) ≃ₗ[k]
          (orderedTensor (fun i => (Y false i).obj) ⟶ orderedTensor fun i => (Y true i).obj)) := by
    subst hR
    have h (b : Bool) := nonempty_iso_rows (hp b) (fun v hv => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      obtain ⟨x, -, hx, -⟩ := exists_line d hd b ⟨i, hi⟩
      exact (hφ hx ▸ h₁ x _ hx).trans hx.symm) (hX b) (hY b)
    exact ⟨Linear.homCongr k (h false).some (h true).some⟩
  exact key hR (fun b i => (exists_line d hd b i).imp fun _ h => ⟨h.1, h.2.1⟩)
    fun b i => (exists_line d' hd' b i).imp fun _ h => ⟨h.1, h.2.1⟩

end FurtherNotions.RTDefect

end
