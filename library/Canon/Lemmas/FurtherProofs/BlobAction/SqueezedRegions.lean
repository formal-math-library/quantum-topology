/-
Squeezing a ball of a region.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.EquivalentDiagrams

/-!
# Squeezing a ball of a region

If a region arises from a larger one by squeezing one of its balls to a smaller ball, then each
field in the larger region can be squeezed to a field in the smaller one, and all fields in the
smaller region arise in this way.

## Main definitions

* `PLBlob.Region.IsSqueeze e e' g`: the region `e'` arises from `e` by squeezing a ball.
* `PLBlob.Region.squeeze`: squeezing the fields in `e`.

## Main results

* `PLBlob.Region.IsSqueeze.exists_squeeze_eq`: each field in `e'` is squeezed.
-/

open PLBlob PLBlob.SystemOfFields
open scoped Classical

noncomputable section

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

namespace SystemOfFields.IsChange

variable {V Q : Finset (Blob X)} {b : Blob X} {x y : S.Field X}

/-- Changes outside a blob do not change the restriction to it. -/
theorem restrict_eq (h : S.IsChange V x y) (hV : ∀ c ∈ V, Minimal (· ∈ Q) c) (hb : b ∈ Q)
    (hVb : ∀ c ∈ V, ¬c ≤ b) (hx : S.IsCut Q x) : S.restrict b y = S.restrict b x := by
  induction h with
  | refl => rfl
  | tail h' h ih =>
    obtain ⟨-, c, hc, e, rfl⟩ := h
    exact ((isCut h' hV hx).restrict_replace (hV c hc) hb (hVb c hc) e).trans ih

/-- A field is determined by its restrictions to the blobs in which it is changed. -/
theorem eq_of_restrict_eq (h : S.IsChange V x y) (hV : ∀ c ∈ V, Minimal (· ∈ Q) c)
    (hx : S.IsCut Q x) (hxy : ∀ c ∈ V, S.restrict c x = S.restrict c y) : x = y := by
  induction V using Finset.induction_on with
  | empty => exact ((Relation.reflTransGen_iff_eq fun y ⟨_, a, ha, _⟩ =>
      Finset.notMem_empty a ha).1 h).symm
  | insert a V ha ih =>
    have h' := h.of_insert hV ha hx
    rw [← hxy a (Finset.mem_insert_self a V),
      hx.replace_restrict_self (hV a (Finset.mem_insert_self a V))] at h'
    exact ih h' (fun c hc => hV c (Finset.mem_insert_of_mem hc)) fun c hc =>
      hxy c (Finset.mem_insert_of_mem hc)

end SystemOfFields.IsChange

namespace Region

variable {e e' : Region S X} {E E' D : Blob X} {Q : Finset (Blob X)} {x x' : S.Field X}

/-- The balls of a region are minimal. -/
theorem minimal_of_subset (hQ : Q ⊆ e.blobs) (hD : D ∈ Q) : Minimal (· ∈ Q) D :=
  ⟨hD, fun _ hb hbD => (e.isAntichain.eq (hQ hb) (hQ hD) hbD).ge⟩

theorem minimal (hD : D ∈ e.blobs) : Minimal (· ∈ e.blobs) D := minimal_of_subset subset_rfl hD

theorem isInside_of_isChange (h : S.IsChange e.blobs e.field x) (hQ : Q ⊆ e.blobs) :
    e.IsInside Q x := by
  refine ⟨fun b hb => ⟨b, hQ hb, le_rfl⟩, ?_, h.symm e.isAntichain⟩
  rw [Finset.union_eq_right.2 hQ]
  exact h.isCut (fun _ => minimal) e.isCut

theorem IsInside.isCut_blobs (h : e.IsInside Q x) : S.IsCut e.blobs x :=
  h.2.1.mono Finset.subset_union_right

theorem IsInside.bd_restrict (h : e.IsInside Q x) (hD : D ∈ e.blobs) :
    S.bd (S.restrict D x) = S.bd (S.restrict D e.field) :=
  (h.2.2.bd_restrict (fun _ => minimal) hD h.isCut_blobs).symm

/-- A field in a region is determined by its restrictions to the balls of the region. -/
theorem IsInside.eq_of_restrict_eq (h : e.IsInside Q x) (h' : e.IsInside Q x')
    (hx : ∀ D ∈ e.blobs, S.restrict D x = S.restrict D x') : x = x' :=
  IsChange.eq_of_restrict_eq (h.2.2.trans (h'.2.2.symm e.isAntichain)) (fun _ => minimal)
    h.isCut_blobs hx

/-- The region `e'` arises from the region `e` by **squeezing** its ball `E` to a smaller one. -/
structure IsSqueeze (e e' : Region S X) (g : E.ball.Homeo E'.ball) : Prop where
  le : e' ≤ e
  mem : E ∈ e.blobs
  le_ball : E' ≤ E
  blobs_eq : e'.blobs = insert E' (e.blobs.erase E)
  bd_eq : S.map g.boundary (S.bd (S.restrict E e.field)) = S.bd (S.restrict E' e'.field)

namespace IsSqueeze

variable {g : E.ball.Homeo E'.ball} (h : IsSqueeze e e' g)
include h

theorem mem' : E' ∈ e'.blobs := h.blobs_eq ▸ Finset.mem_insert_self _ _

theorem erase_subset : e.blobs.erase E ⊆ e'.blobs := h.blobs_eq ▸ Finset.subset_insert _ _

theorem notMem_erase : E' ∉ e.blobs.erase E := fun h' =>
  (Finset.mem_erase.1 h').1 (e.isAntichain.eq (Finset.mem_of_mem_erase h') h.mem h.le_ball)

end IsSqueeze

variable (e') in
/-- A field in the region `e`, squeezed. -/
def squeeze (g : E.ball.Homeo E'.ball) (x : S.Field X) : S.Field X :=
  S.replace E' (S.map g (S.restrict E x)) (S.replace E (S.restrict E e'.field) x)

namespace IsSqueeze

variable {g : E.ball.Homeo E'.ball} (h : IsSqueeze e e' g)
include h

/-- Before the restriction to `E'` is changed, a squeezed field agrees with the field of `e'` on
`E`. -/
theorem isChange_replace (hx : S.IsChange e.blobs e.field x) :
    S.IsChange (e.blobs.erase E) (S.replace E (S.restrict E e'.field) x) e'.field := by
  have h1 : S.IsChange (insert E (e.blobs.erase E)) x e'.field := by
    rw [Finset.insert_erase h.mem]
    exact (hx.symm e.isAntichain).trans (h.le.2.2.symm e.isAntichain)
  refine h1.of_insert (fun c hc => minimal ?_) (Finset.notMem_erase _ _)
    (hx.isCut (fun _ => minimal) e.isCut)
  rwa [Finset.insert_erase h.mem] at hc

theorem isCut_replace (hx : S.IsChange e.blobs e.field x) :
    S.IsCut e'.blobs (S.replace E (S.restrict E e'.field) x) :=
  ((h.isChange_replace hx).symm (e.isAntichain.subset (Finset.erase_subset _ _))).isCut
    (fun _ hc => minimal (h.erase_subset hc)) e'.isCut

theorem isChange_squeeze (hx : S.IsChange e.blobs e.field x) :
    S.IsChange e'.blobs e'.field (squeeze e' g x) := by
  have h1 := (h.isChange_replace hx).symm (e.isAntichain.subset (Finset.erase_subset _ _))
  have h2 := h1.mono (W := e'.blobs) (Q := e'.blobs) (fun c hc => minimal (h.erase_subset hc))
    subset_rfl (fun c hc => ⟨c, h.erase_subset hc, le_rfl⟩) e'.isCut
  exact h2.tail ⟨h.isCut_replace hx, E', h.mem', _, rfl⟩

theorem bd_restrict_replace (hx : S.IsChange e.blobs e.field x) :
    S.bd (S.restrict E' (S.replace E (S.restrict E e'.field) x)) =
      S.map g.boundary (S.bd (S.restrict E x)) := by
  rw [← (h.isChange_replace hx).bd_restrict (fun c hc => minimal (h.erase_subset hc)) h.mem'
    (h.isCut_replace hx), ← h.bd_eq, hx.bd_restrict (fun _ => minimal) h.mem e.isCut]

theorem restrict_squeeze (hx : S.IsChange e.blobs e.field x) :
    S.restrict E' (squeeze e' g x) = S.map g (S.restrict E x) :=
  (h.isCut_replace hx).restrict_replace_self (minimal h.mem')
    ((h.bd_restrict_replace hx).trans (S.bd_map _ _).symm)

theorem restrict_squeeze_of_ne (hx : S.IsChange e.blobs e.field x) (hD : D ∈ e.blobs.erase E) :
    S.restrict D (squeeze e' g x) = S.restrict D x := by
  have hD' := Finset.mem_of_mem_erase hD
  rw [squeeze, (h.isCut_replace hx).restrict_replace (minimal h.mem') (h.erase_subset hD) fun h' =>
    h.notMem_erase (e'.isAntichain.eq h.mem' (h.erase_subset hD) h' ▸ hD),
    (hx.isCut (fun _ => minimal) e.isCut).restrict_replace (minimal h.mem) hD' fun h' =>
      Finset.ne_of_mem_erase hD (e.isAntichain.eq h.mem hD' h').symm]

/-- Squeezing commutes with changes in the other balls. -/
theorem squeeze_replace (hx : S.IsChange e.blobs e.field x) (hD : D ∈ e.blobs.erase E)
    (f : S.Field D.ball) : squeeze e' g (S.replace D f x) = S.replace D f (squeeze e' g x) := by
  have hcut := hx.isCut (fun _ => minimal) e.isCut
  have hD' := Finset.mem_of_mem_erase hD
  have hne : E ≠ D := (Finset.ne_of_mem_erase hD).symm
  have hne' : E' ≠ D := fun h' => h.notMem_erase (h' ▸ hD)
  rw [squeeze, squeeze, hcut.restrict_replace (minimal hD') h.mem fun h' =>
    hne (e.isAntichain.eq hD' h.mem h').symm, hcut.replace_comm (minimal h.mem) (minimal hD') hne,
    (h.isCut_replace hx).replace_comm (minimal h.mem') (minimal (h.erase_subset hD)) hne']

/-- Squeezing after a change of the restriction to `E`. -/
theorem squeeze_replace_self (hx : S.IsChange e.blobs e.field x) (f : S.Field E.ball) :
    squeeze e' g (S.replace E f x) = S.replace E' (S.map g f) (squeeze e' g x) := by
  have hcut := hx.isCut (fun _ => minimal) e.isCut
  have hbd := h.bd_restrict_replace hx
  by_cases hf : S.bd (S.restrict E x) = S.bd f
  · have hc : S.bd (S.restrict E x) = S.bd (S.restrict E e'.field) := by
      rw [hx.bd_restrict (fun _ => minimal) h.mem e.isCut]
      exact (h.le.bd_restrict h.mem).symm
    rw [squeeze, squeeze, hcut.restrict_replace_self (minimal h.mem) hf,
      hcut.replace_replace (minimal h.mem) hc,
      (h.isCut_replace hx).replace_replace (minimal h.mem') (by rw [hbd, S.bd_map, hf])]
  · rw [hcut.replace_of_ne h.mem hf, ((h.isChange_squeeze hx).isCut (fun _ => minimal)
      e'.isCut).replace_of_ne h.mem']
    rw [h.restrict_squeeze hx, S.bd_map, S.bd_map]
    exact fun h' => hf (S.restricts_unique (h' ▸ S.restricts_map g.boundary _)
      (S.restricts_map g.boundary (S.bd f)))

/-- Each field in the region `e'` is squeezed. -/
theorem exists_squeeze_eq (hx : S.IsChange e'.blobs e'.field x') :
    ∃ x, S.IsChange e.blobs e.field x ∧ squeeze e' g x = x' := by
  have h1 := (isInside_of_isChange hx (Finset.empty_subset _)).trans h.le
  have h2 := h1.2.2.symm e.isAntichain
  have hcut := h1.isCut_blobs
  obtain ⟨f, hf⟩ := S.exists_restricts_homeo g (S.restrict E' x')
  rw [S.restricts_homeo_iff] at hf
  have hbd : S.bd (S.restrict E x') = S.bd f := by
    refine S.restricts_unique (S.restricts_map g.boundary _) ?_
    rw [h1.bd_restrict h.mem, h.bd_eq, ← hx.bd_restrict (fun _ => minimal) h.mem' e'.isCut, ← hf,
      S.bd_map]
    exact S.restricts_map g.boundary _
  have h3 : S.IsChange e.blobs e.field (S.replace E f x') := h2.tail ⟨hcut, E, h.mem, f, rfl⟩
  refine ⟨_, h3, (isInside_of_isChange (h.isChange_squeeze h3)
    (Finset.empty_subset _)).eq_of_restrict_eq (isInside_of_isChange hx (Finset.empty_subset _))
      fun D hD => ?_⟩
  rw [h.blobs_eq, Finset.mem_insert] at hD
  rcases hD with rfl | hD
  · rw [h.restrict_squeeze h3, hcut.restrict_replace_self (minimal h.mem) hbd, hf]
  · rw [h.restrict_squeeze_of_ne h3 hD, hcut.restrict_replace (minimal h.mem)
      (Finset.mem_of_mem_erase hD) fun h' => Finset.ne_of_mem_erase hD
        (e.isAntichain.eq h.mem (Finset.mem_of_mem_erase hD) h').symm]

/-- The restriction to `E` of a field in `e'` depends only on its restriction to `E'`. -/
theorem restrict_replace (hx : S.IsChange e'.blobs e'.field x') {w : S.Field E'.ball}
    (hw : S.bd (S.restrict E' e'.field) = S.bd w) :
    S.restrict E (S.replace E' w x') = S.restrict E (S.replace E' w e'.field) := by
  have hQ : ∀ c ∈ e'.blobs, Minimal (· ∈ e'.blobs ∪ e.blobs) c :=
    minimal_of_le e'.isAntichain e.isAntichain h.le.1 Finset.subset_union_left
      fun b hb => Finset.mem_union.1 hb
  have hcut : S.IsCut (e'.blobs ∪ e.blobs) e'.field := h.le.2.1
  have h1 := (h.blobs_eq ▸ hx).of_insert (fun c hc => hQ c (h.blobs_eq ▸ hc)) h.notMem_erase hcut
  have h2 := h1.replace (fun c hc => hQ c (h.erase_subset hc)) (hQ E' h.mem') h.notMem_erase
    (hcut.replace (hQ E' h.mem') _) w
  rw [hcut.replace_replace (hQ E' h.mem') hw] at h2
  refine h2.restrict_eq (fun c hc => hQ c (h.erase_subset hc)) (Finset.mem_union_right _ h.mem)
    (fun c hc hcE => ?_) (hcut.replace (hQ E' h.mem') w)
  exact Finset.ne_of_mem_erase hc (e.isAntichain.eq (Finset.mem_of_mem_erase hc) h.mem hcE)

end IsSqueeze

end Region

end PLBlob
