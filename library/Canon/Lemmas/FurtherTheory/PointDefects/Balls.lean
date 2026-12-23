import Canon.DefectTQFT.Bord.Points
import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.FurtherTheory.PointDefects.EndSign

/-!
# Balls around points

The sphere around a point of label `x` bounds a ball, the cone on it with that point as apex; no
other sphere does, and two such balls are isomorphic.

## Main results

* `FurtherTheory.exists_isPointBall`: the ball around a point.
* `FurtherTheory.class_mk_eq_of_isPointBall`: its boundary is the sphere around the point.
* `FurtherTheory.toHom_eq_of_isPointBall`: balls around points of one label and sign are equal.
-/

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory

section Complex

theorem equivalent_of_reverse {n c : ℕ} {L : Fin (n + 1) → Type u} {K K' : StratifiedComplex L c}
    (h : Equivalent K.reverse K'.reverse) : Equivalent K K' := by
  obtain ⟨e⟩ := h
  rw [← reverse_reverse_eq K, ← reverse_reverse_eq K']
  exact ⟨e.reverse⟩

variable {n : ℕ} {L : Fin (n + 1) → Type u} {K : StratifiedComplex L 1} {a : ℕ} {x : L 0} {ε : ℤˣ}

/-- The cone on the sphere `K`, with the positive direction inwards, whose apex is a point with the
label `x` and the sign `ε`. -/
def ballComplex (K : StratifiedComplex L 1) (a : ℕ) (x : L 0) (ε : ℤˣ) : StratifiedComplex L 0 :=
  { coneOver K.reverse a ⟨0, x⟩ (Nat.zero_le _) with
    orient := fun s => if s = {a} then ε else
      (coneOver K.reverse a ⟨0, x⟩ (Nat.zero_le _)).orient s
    orient_eq_one := fun s h => by
      rw [if_neg fun hs => h ⟨0, x⟩ (if_pos hs) (by simp [hs])]
      exact (coneOver K.reverse a ⟨0, x⟩ (Nat.zero_le _)).orient_eq_one s h }

theorem label_ballComplex (s : Finset ℕ) :
    (ballComplex K a x ε).label s = if s = {a} then some ⟨0, x⟩ else K.label (s.erase a) :=
  rfl

theorem orient_ballComplex_apex : (ballComplex K a x ε).orient {a} = ε :=
  if_pos rfl

theorem mem_faces_ballComplex {s : Finset ℕ} :
    s ∈ (ballComplex K a x ε).faces ↔ s = {a} ∨ s.erase a ∈ K.faces := by
  rw [mem_faces, label_ballComplex]
  split_ifs with h <;> simp [h, mem_faces]

theorem vertices_subset_ballComplex (ha : a ∉ K.vertices) :
    K.vertices ⊆ (ballComplex K a x ε).vertices := fun v hv => by
  have hav : a ∉ ({v} : Finset ℕ) := fun h => ha (mem_singleton.1 h ▸ hv :)
  exact mem_faces_ballComplex.2 (.inr (by rwa [erase_eq_of_notMem hav]))

theorem isConeAt_ballComplex : IsConeAt (ballComplex K a x ε) a := by
  have h := isConeAt_coneOver K.reverse a ⟨0, x⟩ (Nat.zero_le _)
  exact ⟨h.apex, h.insert_mem, h.label_insert⟩

theorem link_ballComplex (ha : a ∉ K.vertices) : (ballComplex K a x ε).link a = K.reverse := by
  rw [← link_coneOver (K := K.reverse) ha ⟨0, x⟩ (Nat.zero_le _)]
  refine ext_of_isTop (fun s => rfl) fun s hs => ?_
  have hs' := (mem_faces_link.1 hs.mem_faces)
  rw [orient_link hs, orient_link (show ((coneOver K.reverse a ⟨0, x⟩ _).link a).IsTop s from hs)]
  exact congrArg (· * _) (if_neg fun h => by
    obtain ⟨v, hv⟩ := hs'.2.1
    exact hs'.1 (mem_singleton.1 (h ▸ mem_insert_of_mem hv) ▸ hv))

theorem orient_ballComplex (ha : a ∉ K.vertices) {t : Finset ℕ} (ht : K.IsTop t) :
    (ballComplex K a x ε).orient (insert a t) = -(K.orient t * shuffleSign t {a}) := by
  have hat : a ∉ t := fun h => ha (mem_vertices_of_mem ht.mem_faces h)
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces ht.mem_faces
  have hne : insert a t ≠ {a} := fun h =>
    hat (mem_singleton.1 (h ▸ mem_insert_of_mem hv) ▸ hv)
  obtain ⟨y, hy, hyc⟩ := id ht
  have hT : (coneOver K.reverse a ⟨0, x⟩ (Nat.zero_le _)).IsTop (insert a t) :=
    ⟨y, by rw [label_coneOver, if_neg hne, erase_insert hat]; exact hy,
      by rw [card_insert_of_notMem hat]; omega⟩
  rw [show (ballComplex K a x ε).orient (insert a t) = _ from if_neg hne, orient_coneOver hT hne,
    erase_insert hat, orient_reverse ht, neg_mul]

/-- The link of a vertex on the boundary of a ball. -/
theorem link_ballComplex_of_mem (ha : a ∉ K.vertices) {v : ℕ} (hv : v ∈ K.vertices) :
    (ballComplex K a x ε).link v = (K.endCone v 1).map (apexMap a id) := by
  have hva : v ≠ a := fun h => ha (h ▸ hv)
  have ho : Set.InjOn (id : ℕ → ℕ) (K.link v).vertices := Set.injOn_id _
  have hb : ∀ p ∈ (K.link v).vertices, id p ≠ a := fun p hp h => ha (h ▸ vertices_link_subset hp)
  have hmem : ∀ σ, σ ∈ ((ballComplex K a x ε).link v).faces ↔
      σ ∈ ((K.endCone v 1).map (apexMap a id)).faces := fun σ => by
    rw [mem_faces_link, mem_faces_apexCone ho hb, mem_faces_ballComplex, erase_insert_of_ne hva]
    constructor
    · rintro ⟨hvσ, hne, h | h⟩
      · exact absurd (mem_singleton.1 (h ▸ mem_insert_self v σ)) hva
      · exact ⟨hne, _, ⟨fun h' => hvσ (mem_of_mem_erase h'), h⟩, image_id.symm⟩
    · rintro ⟨hne, t, ⟨hvt, ht⟩, he⟩
      rw [image_id] at he
      exact ⟨fun h => hvt (he ▸ mem_erase.2 ⟨hva, h⟩), hne, .inr (he ▸ ht)⟩
  have hlab : ∀ σ, ((ballComplex K a x ε).link v).label σ =
      ((K.endCone v 1).map (apexMap a id)).label σ := fun σ => by
    by_cases hσ : σ ∈ ((ballComplex K a x ε).link v).faces
    · obtain ⟨hvσ, hne, -⟩ := mem_faces_link.1 hσ
      obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho hb).1 ((hmem σ).1 hσ)
      rw [label_link_of_mem hσ, label_apexCone ho hb ((hmem σ).1 hσ) ht he, label_ballComplex,
        if_neg (show insert v σ ≠ {a} from
          fun h => hva (mem_singleton.1 (h ▸ mem_insert_self v σ))), erase_insert_of_ne hva, he,
        image_id]
    · rw [Option.not_isSome_iff_eq_none.1 hσ,
        Option.not_isSome_iff_eq_none.1 fun h => hσ ((hmem σ).2 h)]
  refine ext_of_isTop hlab fun σ hσ => ?_
  have hσ' : ((K.endCone v 1).map (apexMap a id)).IsTop σ := by
    obtain ⟨y, hy, hyc⟩ := hσ
    exact ⟨y, (hlab σ).symm.trans hy, hyc⟩
  obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho hb).1 hσ'.mem_faces
  rw [orient_link hσ, orient_apexCone ho hb hv hσ' ht he]
  have haσ := mem_of_isTop_apexCone ho hb hv hσ'
  rw [image_id] at he ⊢
  have hat : a ∉ t := he ▸ notMem_erase a σ
  have hσt : σ = insert a t := by rw [← he, insert_erase haσ]
  have htop : K.IsTop (insert v t) := by
    obtain ⟨y, hy, hyc⟩ := hσ
    rw [hlab, label_apexCone ho hb hσ'.mem_faces ht (he.trans image_id.symm)] at hy
    refine ⟨y, hy, ?_⟩
    rw [card_insert_of_notMem ht.1]
    rw [hσt, card_insert_of_notMem hat] at hyc
    omega
  rw [hσt, Finset.insert_comm, orient_ballComplex ha htop, relabelSign_id,
    shuffleSign_insert_left ht.1, shuffleSign_insert_left hat, shuffleSign_singleton_swap hva]
  simp only [mul_neg, neg_neg, one_mul, mul_one]
  rw [show K.orient (insert v t) * (shuffleSign t {a} * shuffleSign {a} {v}) *
      (shuffleSign t {v} * shuffleSign {a} {v}) = K.orient (insert v t) * shuffleSign t {v} *
      shuffleSign t {a} * (shuffleSign {a} {v} * shuffleSign {a} {v}) by ac_rfl,
    Int.units_mul_self, mul_one]

theorem equivalentRel_link_ballComplex (ha : a ∉ K.vertices) {v : ℕ} (hv : v ∈ K.vertices) :
    EquivalentRel (K.link v).faces ((ballComplex K a x ε).link v, id) (K.endCone v 1, (· + 1)) := by
  have h : EquivalentRel (K.link v).faces (K.endCone v 1, (· + 1)) (K.endCone v 1, (· + 1)) :=
    ⟨Iso.refl _, Iso.fixes_refl _ _ _ fun t ht w h0 h1 => by
      refine markPoint_mem_points ?_ (add_left_injective 1).injOn h0 h1
      obtain ⟨hvt, hne, hins⟩ := mem_faces_link.1 ht
      have h0t : (t.image (· + 1)).erase 0 = t.image (· + 1) :=
        erase_eq_of_notMem fun h => by
          obtain ⟨w, -, hw⟩ := mem_image.1 h
          omega
      refine mem_faces_endCone.2 ⟨hne.image _, ?_⟩
      rw [h0t, image_image]
      exact (image_id (s := t)).symm ▸ ⟨hvt, hins⟩⟩
  have h' := h.map (f := apexMap a id) (injOn_apexMap (Set.injOn_id _) fun p hp h =>
    ha (h ▸ vertices_link_subset hp))
  rwa [← link_ballComplex_of_mem ha hv, show apexMap a id ∘ (· + 1) = id from
    funext fun p => apexMap_succ a id p] at h'

end Complex

section Ball

variable {n : ℕ} {E : DefectData.{u} (n + 1)} {S : DefectObj E} {x : E.Label 0} {ε : ℤˣ}

/-- The ball on the sphere around a point. -/
def pointBall (S : DefectObj E) (a : ℕ) (ha : a ∉ S.complex.vertices) (x : E.Label 0) (ε : ℤˣ)
    (h : Class.mk S.complex = E.adjacency 0 x ε) : DefectBordism (DefectObj.empty E) S where
  complex := ballComplex S.complex a x ε
  inMap := id
  outMap := id
  injOn_in := Set.injOn_id _
  injOn_out := Set.injOn_id _
  label_in _ hs := nomatch (show false = true from hs)
  label_out s hs := by
    have hsa : a ∉ s := fun h => ha (mem_vertices_of_mem hs h)
    have hne : s ≠ {a} := fun h => hsa (h ▸ mem_singleton_self a)
    rw [image_id, label_ballComplex, if_neg hne, erase_eq_of_notMem hsa]
  disjoint_ends := Set.disjoint_left.2 fun _ ⟨_, hv, _⟩ _ => nomatch (show false = true from hv)
  isModelled v hv _ hv' := by
    obtain rfl : v = a := by
      by_contra hva
      rcases mem_faces_ballComplex.1 hv with h | h
      · exact hva (singleton_injective h)
      · rw [erase_eq_of_notMem fun h => hva (mem_singleton.1 h).symm] at h
        exact hv' ⟨v, h, rfl⟩
    refine ⟨⟨0, x⟩, 1, if_pos rfl, Nat.zero_le _, .inr ⟨0, x, ε, S.complex, rfl, h, fun _ => ?_,
      fun h => absurd h (lt_irrefl _), fun _ => rfl, ?_⟩⟩
    · rw [one_mul, orient_ballComplex_apex]
    · have hj : joinSphere 1 (⟨0, x⟩ : Σ i, E.Label i) 1 S.complex =
          S.complex.reverse.map (2 * · + 1) :=
        joinSphere_self (⟨0, x⟩ : Σ i, E.Label i) 1 S.complex
      rw [link_ballComplex ha]
      exact hj ▸ ⟨(exists_iso_map _ fun p _ q _ hpq => by simpa using hpq).choose⟩
  cone_in _ hv := nomatch (show false = true from hv)
  cone_out v hv := equivalentRel_link_ballComplex ha hv

/-- The ball on the sphere around a point is the ball around such a point. -/
theorem isPointBall_pointBall {a : ℕ} {ha : a ∉ S.complex.vertices}
    (h : Class.mk S.complex = E.adjacency 0 x ε) : IsPointBall (pointBall S a ha x ε h) x ε := by
  refine ⟨a, isConeAt_ballComplex, if_pos rfl, orient_ballComplex_apex,
    fun s hs has => ⟨s, ?_, image_id⟩⟩
  have h := (mem_faces_ballComplex.1 hs).resolve_left fun h => has (h ▸ mem_singleton_self a)
  rwa [erase_eq_of_notMem has] at h

/-- The sphere around a point bounds a ball. -/
theorem exists_isPointBall (S : DefectObj E) (x : E.Label 0) (ε : ℤˣ)
    (h : Class.mk S.complex = E.adjacency 0 x ε) :
    ∃ B : DefectBordism (DefectObj.empty E) S, IsPointBall B x ε :=
  have ⟨a, ha⟩ := S.complex.finite_vertices.exists_notMem
  ⟨pointBall S a ha x ε h, isPointBall_pointBall h⟩

/-- A ball is the cone on its boundary, up to the names of the vertices. -/
theorem complex_eq_of_isPointBall {B : DefectBordism (DefectObj.empty E) S} (h : IsPointBall B x ε)
    {b : ℕ} (hb : b ∉ S.complex.vertices) :
    ∃ r : ℕ → ℕ, Set.InjOn r (ballComplex S.complex b x ε).vertices ∧
      (∀ v ∈ S.complex.vertices, B.outMap v = r v) ∧
      B.complex = (ballComplex S.complex b x ε).map r := by
  obtain ⟨a, hcone, hlab, hor, hbase⟩ := h
  have hao : ∀ v ∈ S.complex.vertices, B.outMap v ≠ a := fun v hv hva => by
    have h := B.label_out {v} hv
    rw [image_singleton, hva, hlab] at h
    have := S.complex.card_le h.symm
    simp at this
  set r := Function.update B.outMap b a with hr
  have hrb : r b = a := Function.update_self _ _ _
  have hrv : ∀ v ∈ S.complex.vertices, r v = B.outMap v := fun v hv =>
    Function.update_of_ne (fun h => hb (by rwa [← h])) _ _
  have himg : ∀ s ∈ S.complex.faces, s.image r = s.image B.outMap := fun s hs =>
    image_congr fun v hv => hrv v (mem_vertices_of_mem hs hv)
  have hvert : ∀ v ∈ (ballComplex S.complex b x ε).vertices, v = b ∨ v ∈ S.complex.vertices :=
    fun v hv => by
      rcases mem_faces_ballComplex.1 hv with h | h
      · exact .inl (singleton_injective h)
      · by_cases hvb : v = b
        · exact .inl hvb
        · rw [erase_eq_of_notMem fun h => hvb (mem_singleton.1 h).symm] at h
          exact .inr h
  have hinj : Set.InjOn r (ballComplex S.complex b x ε).vertices := by
    intro v hv w hw hvw
    rcases hvert v hv with h | h <;> rcases hvert w hw with h' | h'
    · exact h.trans h'.symm
    · exact absurd ((hrv w h').symm.trans (hvw.symm.trans (h ▸ hrb))) (hao w h')
    · exact absurd ((hrv v h).symm.trans (hvw.trans (h' ▸ hrb))) (hao v h)
    · exact B.injOn_out h h' ((hrv v h).symm.trans (hvw.trans (hrv w h')))
  refine ⟨r, hinj, fun v hv => (hrv v hv).symm, eq_map hinj (fun s hs => ?_) (fun t ht => ?_)
    fun s hs => ?_⟩
  · by_cases hsb : s = {b}
    · rw [hsb, image_singleton, hrb, hlab, label_ballComplex, if_pos rfl]
    have ht := (mem_faces_ballComplex.1 hs).resolve_left hsb
    have hat : a ∉ (s.erase b).image B.outMap := fun h => by
      obtain ⟨v, hv, hva⟩ := mem_image.1 h
      exact hao v (mem_vertices_of_mem ht hv) hva
    have htf : (s.erase b).image B.outMap ∈ B.complex.faces := by
      rw [mem_faces, B.label_out _ ht]; exact ht
    have hle : B.complex.label ((s.erase b).image r) = S.complex.label (s.erase b) := by
      rw [himg _ ht, B.label_out _ ht]
    rw [label_ballComplex, if_neg hsb, ← hle]
    by_cases hbs : b ∈ s
    · conv_lhs => rw [← insert_erase hbs, image_insert, hrb, himg _ ht]
      rw [himg _ ht]
      exact hcone.label_insert _ htf fun h => hat (h ▸ mem_singleton_self a)
    · rw [erase_eq_of_notMem hbs]
  · by_cases hta : t = {a}
    · exact ⟨{b}, isConeAt_ballComplex.apex, by rw [image_singleton, hrb, hta]⟩
    have hne : (t.erase a).Nonempty := by
      rw [nonempty_iff_ne_empty, Ne, erase_eq_empty_iff, not_or]
      exact ⟨(nonempty_of_mem_faces ht).ne_empty, hta⟩
    obtain ⟨s, hs, hst⟩ := hbase _ (B.complex.isSome_of_subset ht (erase_subset a t) hne)
      (notMem_erase a t)
    have hbs : b ∉ s := fun h => hb (mem_vertices_of_mem hs h)
    by_cases hat : a ∈ t
    · refine ⟨insert b s, mem_faces_ballComplex.2 (.inr (by rwa [erase_insert hbs])), ?_⟩
      rw [image_insert, hrb, himg s hs, hst, insert_erase hat]
    · refine ⟨s, mem_faces_ballComplex.2 (.inr (by rwa [erase_eq_of_notMem hbs])), ?_⟩
      rw [himg s hs, hst, erase_eq_of_notMem hat]
  · have hbs := isConeAt_ballComplex.mem_of_isTop hs
    by_cases hsb : s = {b}
    · rw [hsb, image_singleton, hrb, hor, orient_ballComplex_apex]
      simp [relabelSign, filter_singleton]
    have ht := (mem_faces_ballComplex.1 hs.mem_faces).resolve_left hsb
    set t := s.erase b with hst
    have hbt : b ∉ t := notMem_erase b s
    have hs' : s = insert b t := (insert_erase hbs).symm
    have hat : a ∉ t.image B.outMap := fun h => by
      obtain ⟨v, hv, hva⟩ := mem_image.1 h
      exact hao v (mem_vertices_of_mem ht hv) hva
    have htf : t.image B.outMap ∈ B.complex.faces := by
      rw [mem_faces, B.label_out _ ht]; exact ht
    have htop : S.complex.IsTop t := by
      obtain ⟨y, hy, hyc⟩ := hs
      rw [label_ballComplex, if_neg hsb] at hy
      refine ⟨y, hy, ?_⟩
      rw [← hst, hs', card_insert_of_notMem hbt] at *
      omega
    have hco : B.complex.IsCoface (t.image B.outMap) a :=
      ⟨hat, hcone.label_insert _ htf fun h => hat (h ▸ mem_singleton_self a)⟩
    have h1 := cofaceSign_outMap B htop hco
    rw [cofaceSign_eq] at h1
    have h2 := relabelSign_insert hbt (hinj.mono fun p hp =>
      mem_vertices_of_mem hs.mem_faces (hs' ▸ hp) : Set.InjOn r (insert b t : Finset ℕ))
    rw [himg t ht, hrb] at h2
    rw [hs', image_insert, hrb, himg t ht, orient_ballComplex hb htop]
    refine mul_right_cancel (b := shuffleSign (t.image B.outMap) {a}) (h1.trans ?_)
    rw [mul_assoc, h2, relabelSign_congr fun v hv => hrv v (mem_vertices_of_mem ht hv), neg_mul,
      mul_assoc, ← mul_assoc (shuffleSign t {b}), Int.units_mul_self, one_mul]

/-- The boundary of a ball around a point is the sphere around that point. -/
theorem class_mk_eq_of_isPointBall {B : DefectBordism (DefectObj.empty E) S}
    (h : IsPointBall B x ε) : Class.mk S.complex = E.adjacency 0 x ε := by
  obtain ⟨b, hb⟩ := S.complex.finite_vertices.exists_notMem
  obtain ⟨r, hr, hout, hB⟩ := complex_eq_of_isPointBall h hb
  have hbv : b ∈ (ballComplex S.complex b x ε).vertices := isConeAt_ballComplex.apex
  have himg : ({b} : Finset ℕ).image r = {r b} := image_singleton r b
  have hlab : B.complex.label {r b} = some ⟨0, x⟩ := by
    rw [hB, ← himg, label_map_image hr (subset_vertexFinset hbv), label_ballComplex, if_pos rfl]
  have hor : B.complex.orient {r b} = ε := by
    have hT : (ballComplex S.complex b x ε).IsTop {b} := ⟨⟨0, x⟩, if_pos rfl, by simp⟩
    rw [hB, ← himg, (orient_map_image hr hT).2, orient_ballComplex_apex]
    simp [relabelSign, filter_singleton]
  have hlink : B.complex.link (r b) = S.complex.reverse.map r := by
    rw [hB, link_map hr hbv, link_ballComplex hb]
  have hrb : r b ∈ B.complex.vertices := mem_faces.2 (by rw [hlab]; rfl)
  obtain ⟨y, o, hy, -, hmod⟩ := B.isModelled (r b) hrb
    (fun ⟨_, hv, _⟩ => nomatch (show false = true from hv)) fun ⟨v, hv, hvb⟩ =>
      hb (hr (vertices_subset_ballComplex hb hv) hbv ((hout v hv).symm.trans hvb) ▸ hv)
  obtain rfl := Option.some_inj.1 (hlab.symm.trans hy)
  rcases hmod with ⟨h0, -, -⟩ | ⟨i, y, ε', T, hxy, hT, h4, -, h6, ⟨e⟩⟩
  · exact absurd (congrArg Fin.val h0) (by simp)
  obtain rfl : i = 0 := Fin.ext (congrArg (fun z => (z.1 : ℕ)) hxy).symm
  obtain rfl : x = y := eq_of_heq (Sigma.mk.inj hxy).2
  obtain rfl := h6 rfl
  have hε : ε' = ε := by rw [← hor, ← h4 rfl, one_mul]
  have hj : joinSphere 1 (⟨0, x⟩ : Σ i, E.Label i) 1 T = T.reverse.map (2 * · + 1) :=
    joinSphere_self (⟨0, x⟩ : Σ i, E.Label i) 1 T
  obtain ⟨e₁, -⟩ := exists_iso_map S.complex.reverse (f := r)
    (hr.mono (vertices_subset_ballComplex (K := S.complex) hb))
  obtain ⟨e₂, -⟩ := exists_iso_map T.reverse (f := (2 * · + 1)) fun p _ q _ hpq => by
    simpa using hpq
  have e₃ : Iso S.complex.reverse T.reverse := (e₁.trans (hlink ▸ hj ▸ e)).trans e₂.symm
  rw [← hε, ← hT]
  exact class_mk_eq_mk_iff.2 (equivalent_of_reverse ⟨e₃⟩)

/-- Balls around points of the same label and sign are equal. -/
theorem toHom_eq_of_isPointBall {B B' : DefectBordism (DefectObj.empty E) S}
    (h : IsPointBall B x ε) (h' : IsPointBall B' x ε) : B.toHom = B'.toHom := by
  obtain ⟨b, hb⟩ := S.complex.finite_vertices.exists_notMem
  obtain ⟨r, hr, hout, hB⟩ := complex_eq_of_isPointBall h hb
  obtain ⟨r', hr', hout', hB'⟩ := complex_eq_of_isPointBall h' hb
  have hP := (pointBall S b hb x ε (class_mk_eq_of_isPointBall h)).hasEnds
  exact DefectBordism.toHom_eq_of_isoRelEnds
    ((isoRelEnds_of_map hP hr hB (fun _ hv => nomatch (show false = true from hv)) hout).symm.trans
      (isoRelEnds_of_map hP hr' hB' (fun _ hv => nomatch (show false = true from hv)) hout'))

end Ball

end FurtherTheory
