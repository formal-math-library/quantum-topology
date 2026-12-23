import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models

/-!
# Complexes one shift higher

A complex of positive shift has no stratum of index `0`.  Lowering all indices and the shift by one
makes it a complex of one dimension less, with the same links, cones and models, so that a statement
on complexes of shift `0` over all defect data gives the same statement in every shift.

* `FurtherTheory.PointDefects.raise`: indices and shift raised by one; every complex of positive
  shift is of this form (`FurtherTheory.PointDefects.exists_raise_eq`).
* `FurtherTheory.PointDefects.tail`: defect data without the labels of index `0`.
* `FurtherTheory.PointDefects.isModelledAt_raise_iff`: models before and after raising.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory.PointDefects

section Transfer

variable {n n' c c' : ℕ} {L : Fin (n + 1) → Type u} {L' : Fin (n' + 1) → Type u}

theorem vertexFinset_eq_of_faces {P : StratifiedComplex L c} {P' : StratifiedComplex L' c'}
    (h : P'.faces = P.faces) : P'.vertexFinset = P.vertexFinset := by
  ext v
  simp [vertexFinset, vertices, h]

theorem support_eq_of_faces {P : StratifiedComplex L c} {P' : StratifiedComplex L' c'}
    (h : P'.faces = P.faces) (w : ℕ → ℝ) : P'.support w = P.support w := by
  simp [support, vertexFinset_eq_of_faces h]

/-- The realisation depends on the simplices only. -/
theorem points_eq_of_faces {P : StratifiedComplex L c} {P' : StratifiedComplex L' c'}
    (h : P'.faces = P.faces) : P'.points = P.points := by
  ext w
  simp [points, support_eq_of_faces h, vertexFinset_eq_of_faces h, h]

variable {P Q : StratifiedComplex L c} {P' Q' : StratifiedComplex L' c'}

/-- An isomorphism is one of all complexes with the same simplices, labels that agree where the
given ones do, and the same signs on the simplices top in their strata. -/
def isoOfFaces (e : Iso P Q) (hP : P'.faces = P.faces) (hQ : Q'.faces = Q.faces)
    (hlab : ∀ s ∈ P.faces, ∀ t ∈ Q.faces, Q.label t = P.label s → Q'.label t = P'.label s)
    (hPtop : ∀ s, P'.IsTop s → P.IsTop s ∧ P'.orient s = P.orient s)
    (hQtop : ∀ s, Q'.IsTop s → Q.IsTop s ∧ Q'.orient s = Q.orient s) : Iso P' Q' where
  toHomeomorph := (Homeomorph.setCongr (points_eq_of_faces hP)).trans
    (e.toHomeomorph.trans (Homeomorph.setCongr (points_eq_of_faces hQ)).symm)
  isPL x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL (Homeomorph.setCongr (points_eq_of_faces hP) x)
    exact ⟨_, (Homeomorph.setCongr (points_eq_of_faces hP)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  isPL_symm x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL_symm (Homeomorph.setCongr (points_eq_of_faces hQ) x)
    exact ⟨_, (Homeomorph.setCongr (points_eq_of_faces hQ)).continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  labelAt_eq x := by
    have h := e.labelAt_eq (Homeomorph.setCongr (points_eq_of_faces hP) x)
    simp only [labelAt, support_eq_of_faces hP, support_eq_of_faces hQ] at h ⊢
    exact hlab _ (Homeomorph.setCongr (points_eq_of_faces hP) x).2.2.2.1 _
      (e.toHomeomorph (Homeomorph.setCongr (points_eq_of_faces hP) x)).2.2.2.1 h
  orientation_eq s t k hs ht p hsT htT hps hpt ha h0 h0' := by
    rw [(hPtop s hsT).2, (hQtop t htT).2]
    refine e.orientation_eq s t k hs ht
      (fun a => Homeomorph.setCongr (points_eq_of_faces hP) (p a)) (hPtop s hsT).1 (hQtop t htT).1
      (fun a => (support_eq_of_faces hP _).symm.trans_subset (hps a))
      (fun a => (support_eq_of_faces hQ _).symm.trans_subset (hpt a)) (fun w hw => ?_) h0 h0'
    obtain ⟨x, hx, hx'⟩ := ha w hw
    exact ⟨Homeomorph.setCongr (points_eq_of_faces hP) x, hx, hx'⟩

theorem fixes_isoOfFaces {e : Iso P Q} {B : Set (Finset ℕ)} {f f' : ℕ → ℕ} (he : e.Fixes B f f')
    (hP : P'.faces = P.faces) (hQ : Q'.faces = Q.faces) (hlab) (hPtop) (hQtop) :
    (isoOfFaces (P' := P') (Q' := Q') e hP hQ hlab hPtop hQtop).Fixes B f f' := by
  intro s hs w h0 h1
  obtain ⟨x, hx, hx'⟩ := he s hs w h0 h1
  exact ⟨(Homeomorph.setCongr (points_eq_of_faces hP)).symm x, hx, hx'⟩

end Transfer

section Raise

variable {n c : ℕ} {L : Fin (n + 2) → Type u}

/-- The label with its index raised by one. -/
def raiseLabel (x : Σ i : Fin (n + 1), L i.succ) : Σ i, L i := ⟨x.1.succ, x.2⟩

theorem raiseLabel_injective : Function.Injective (raiseLabel (L := L)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain ⟨hij, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := Fin.succ_injective _ hij
  exact congrArg _ (eq_of_heq h)

/-- The complex with all indices and the shift raised by one. -/
def raise (P : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c) :
    StratifiedComplex L (c + 1) where
  label s := (P.label s).map raiseLabel
  label_empty := by simp [P.label_empty]
  finite_faces := by simpa using P.finite_faces
  isSome_of_subset s t hs hts ht := by simpa using P.isSome_of_subset (by simpa using hs) hts ht
  card_le s x hx := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have := P.card_le hy
    simp only [raiseLabel, Fin.val_succ]
    omega
  orient := P.orient
  orient_eq_one s h := P.orient_eq_one s fun x hx hc => h (raiseLabel x) (by simp [hx])
    (by simp only [raiseLabel, Fin.val_succ]; omega)

variable {P Q : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c}

theorem faces_raise : (raise P).faces = P.faces := by
  ext s
  simp [mem_faces, raise]

theorem isTop_raise {s : Finset ℕ} : (raise P).IsTop s ↔ P.IsTop s := by
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨y, hy, by simp only [raiseLabel, Fin.val_succ] at hc; omega⟩
  · rintro ⟨y, hy, hc⟩
    exact ⟨raiseLabel y, by simp [raise, hy], by simp only [raiseLabel, Fin.val_succ]; omega⟩

theorem topOrient_raise (lab : Finset ℕ → Option (Σ i : Fin (n + 1), L i.succ))
    (g : Finset ℕ → ℤˣ) (s : Finset ℕ) :
    topOrient (fun s => (lab s).map raiseLabel) (c + 1) g s = topOrient lab c g s := by
  simp only [topOrient]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨x, hx, hc⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact ⟨y, hy, by simp only [raiseLabel, Fin.val_succ] at hc; omega⟩
  · rintro ⟨y, hy, hc⟩
    exact ⟨raiseLabel y, by simp [hy], by simp only [raiseLabel, Fin.val_succ]; omega⟩

/-- A complex of positive shift has no stratum of index `0`. -/
theorem exists_raise_eq (R : StratifiedComplex L (c + 1)) :
    ∃ P : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c, raise P = R := by
  have h : ∀ s, ∃ y : Option (Σ i : Fin (n + 1), L i.succ), y.map raiseLabel = R.label s := by
    intro s
    rcases hs : R.label s with _ | ⟨i, x⟩
    · exact ⟨none, rfl⟩
    · have hc := R.card_le hs
      have hne := card_pos.2 (nonempty_of_mem_faces (P := R) (s := s) (by rw [mem_faces, hs]; rfl))
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun h0 : i = 0 => by
        subst h0
        simp only [Fin.val_zero] at hc
        omega
      exact ⟨some ⟨j, x⟩, rfl⟩
  choose lab hlab using h
  have hsome : ∀ s, (lab s).isSome = (R.label s).isSome := fun s => by
    rw [← hlab, Option.isSome_map]
  refine ⟨{ label := lab
            label_empty := by
              rw [← Option.not_isSome_iff_eq_none, hsome, R.label_empty]; simp
            finite_faces := by simpa only [hsome] using R.finite_faces
            isSome_of_subset := fun s t hs hts ht => by
              rw [hsome] at hs ⊢
              exact R.isSome_of_subset hs hts ht
            card_le := fun s x hx => by
              have := R.card_le (s := s) (x := raiseLabel x) (by rw [← hlab, hx]; rfl)
              simp only [raiseLabel, Fin.val_succ] at this
              omega
            orient := R.orient
            orient_eq_one := fun s h => R.orient_eq_one s fun x hx hc => ?_ },
    StratifiedComplex.ext (funext hlab) rfl⟩
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ((hlab s).trans hx)
  exact h y hy (by simp only [raiseLabel, Fin.val_succ] at hc; omega)

theorem raise_injective : Function.Injective
    (raise : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c → StratifiedComplex L (c + 1)) :=
  fun _ _ h => StratifiedComplex.ext
    (funext fun s => Option.map_injective raiseLabel_injective (congrArg (fun R => R.label s) h))
    (congrArg (fun R => R.orient) h :)

theorem link_raise (v : ℕ) : (raise P).link v = raise (P.link v) := by
  have hl : ∀ u, ((raise P).link v).label u = (raise (P.link v)).label u := fun u => by
    simp only [link, raise]
    split_ifs <;> simp
  refine ext_of_isTop hl fun s hs => ?_
  have hs' : (P.link v).IsTop s := isTop_raise.1 (hs.imp fun _ h => ⟨(hl s).symm.trans h.1, h.2⟩)
  exact (orient_link hs).trans (orient_link hs').symm

theorem reverse_raise : (raise P).reverse = raise P.reverse :=
  ext_of_isTop (fun _ => rfl) fun _ hs => (orient_reverse (P := raise P) hs).trans
    (orient_reverse (P := P) (isTop_raise.1 hs)).symm

theorem endCone_raise (P : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) (c + 1)) (v : ℕ)
    (κ : ℤˣ) : (raise P).endCone v κ = raise (P.endCone v κ) := by
  have hl : ∀ u, ((raise P).endCone v κ).label u = (raise (P.endCone v κ)).label u := fun u => by
    simp only [endCone, raise]
    split_ifs <;> simp
  refine ext_of_isTop hl fun s hs => ?_
  have hs' : (P.endCone v κ).IsTop s :=
    isTop_raise.1 (hs.imp fun _ h => ⟨(hl s).symm.trans h.1, h.2⟩)
  exact (if_pos hs).trans (if_pos hs').symm

theorem joinSphere_raise (x : Σ i : Fin (n + 1), L i.succ) (o : ℤˣ)
    (S : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) (x.1 + 1)) :
    joinSphere (c + 1) (raiseLabel x) o (raise S) = raise (joinSphere c x o S) := by
  have hr : ((raiseLabel x).1 : ℕ) + 1 - (c + 1) + 1 = x.1 + 1 - c + 1 := by
    simp only [raiseLabel, Fin.val_succ]
    omega
  have hl : ∀ u, joinLabel (c + 1) (raiseLabel x) (raise S) u =
      (joinLabel c x S u).map raiseLabel := fun u => by
    simp only [joinLabel, hr, show ((raiseLabel x).1 : ℕ) + 1 < c + 1 ↔ (x.1 : ℕ) + 1 < c by
      simp only [raiseLabel, Fin.val_succ]; omega]
    split_ifs <;> rfl
  refine ext_of_isTop hl fun s hs => ?_
  have hs' : (joinSphere c x o S).IsTop s :=
    isTop_raise.1 (hs.imp fun _ h => ⟨(hl s).symm.trans h.1, h.2⟩)
  refine (if_pos hs).trans (Eq.trans ?_ (if_pos hs').symm)
  rw [hr]
  rfl

/-- Isomorphisms before and after raising. -/
def isoRaise (e : Iso P Q) : Iso (raise P) (raise Q) :=
  isoOfFaces e faces_raise faces_raise (fun _ _ _ _ h => congrArg (Option.map raiseLabel) h)
    (fun _ hs => ⟨isTop_raise.1 hs, rfl⟩) fun _ hs => ⟨isTop_raise.1 hs, rfl⟩

/-- The isomorphism of the complexes of lower shift. -/
def isoOfRaise (e : Iso (raise P) (raise Q)) : Iso P Q :=
  isoOfFaces e faces_raise.symm faces_raise.symm
    (fun _ _ _ _ h => Option.map_injective raiseLabel_injective h)
    (fun _ hs => ⟨isTop_raise.2 hs, rfl⟩) fun _ hs => ⟨isTop_raise.2 hs, rfl⟩

theorem equivalent_raise : Equivalent (raise P) (raise Q) ↔ Equivalent P Q :=
  ⟨Nonempty.map isoOfRaise, Nonempty.map isoRaise⟩

theorem equivalentRel_of_raise {B : Set (Finset ℕ)} {f f' : ℕ → ℕ}
    (h : EquivalentRel B (raise P, f) (raise Q, f')) : EquivalentRel B (P, f) (Q, f') :=
  h.imp' isoOfRaise fun _ he => fixes_isoOfFaces he _ _ _ _ _

theorem sub_of_raise (h : Sub (raise P) (raise Q)) : Sub P Q :=
  ⟨fun s hs => Option.map_injective raiseLabel_injective (h.label_eq s (faces_raise.superset hs)),
    fun s hs => h.orient_eq s (isTop_raise.2 hs)⟩

/-- Where the plain sphere is empty its sign reverses the transverse sphere. -/
theorem joinSphere_neg_of_eq {n c : ℕ} {L : Fin (n + 1) → Type u} (x : Σ i, L i) (hc : c = x.1 + 1)
    (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    joinSphere c x (-o) S = joinSphere c x o S.reverse := by
  subst hc
  rw [joinSphere_self, joinSphere_self]
  rcases Int.units_eq_one_or o with rfl | rfl <;> simp [reverse_reverse_eq]

variable {adj : ∀ i : Fin (n + 1), L i.castSucc → ℤˣ → Class L (i + 1)}
  {adj' : ∀ i : Fin n, L i.castSucc.succ → ℤˣ → Class (fun i : Fin (n + 1) => L i.succ) (i + 1)}

/-- Models of a complex and of the raised one are the same, when the adjacency maps are those for
the labels of positive index and reverse the sphere with the sign. -/
theorem isModelledAt_raise_iff
    (h : ∀ (i : Fin n) (y : L i.castSucc.succ) (ε : ℤˣ)
      (S : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) (i + 1)),
      Class.mk S = adj' i y ε ↔ Class.mk (raise S) = adj i.succ y ε)
    (hneg : ∀ i y, adj i y (-1) = (adj i y 1).reverse) {v : ℕ} :
    IsModelledAt adj (raise P) v ↔ IsModelledAt adj' P v := by
  constructor
  · rintro ⟨x', o, hx', hc, h'⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hx'
    have hc' : c ≤ x.1 := Nat.le_of_succ_le_succ hc
    rcases h' with ⟨hn, ho, he⟩ | ⟨i, y, ε, S, hxy, hS, ho, hε, -, he⟩
    · refine ⟨x, o, hx, hc', Or.inl ⟨Fin.succ_injective _ hn, fun h => ho (congrArg Nat.succ h),
        equivalent_raise.1 ?_⟩⟩
      rw [← link_raise, ← joinSphere_raise]
      exact he
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.succ = i := Fin.exists_succ_eq.2 fun h0 => by
        subst h0
        exact absurd (congrArg (fun z => (z.1 : ℕ)) hxy) (by simp [raiseLabel])
      obtain rfl : x = ⟨j.castSucc, y⟩ := raiseLabel_injective hxy
      obtain rfl := hε (Nat.succ_pos _)
      obtain ⟨S, rfl⟩ := exists_raise_eq S
      have he' : Equivalent (P.link v) (joinSphere (c + 1) ⟨j.castSucc, y⟩ o S) := by
        rw [← equivalent_raise, ← link_raise, ← joinSphere_raise]
        exact he
      by_cases hj : (j : ℕ) = 0 ∧ o = -1
      · obtain ⟨hj, rfl⟩ := hj
        obtain rfl : c = 0 := Nat.le_zero.1 (hj ▸ hc')
        refine ⟨⟨j.castSucc, y⟩, 1, hx, hc', Or.inr ⟨j, y, -1, S.reverse, rfl, ?_, fun hjc => ?_,
          fun h => absurd h (by omega), fun _ => rfl, ?_⟩⟩
        · rw [h, ← reverse_raise, hneg, ← hS]
          rfl
        · rw [one_mul, ← mul_one (-1 : ℤˣ)]
          exact ho (congrArg Nat.succ hjc)
        · rw [← joinSphere_neg_of_eq _ (by simp [hj])]
          exact he'
      · exact ⟨⟨j.castSucc, y⟩, o, hx, hc', Or.inr ⟨j, y, 1, S, rfl, (h j y 1 S).2 hS,
          fun hjc => ho (congrArg Nat.succ hjc), fun _ => rfl,
          fun h0 => (Int.units_eq_one_or o).resolve_right fun ho => hj ⟨h0, ho⟩, he'⟩⟩
  · rintro ⟨x, o, hx, hc, h'⟩
    refine ⟨raiseLabel x, ?_⟩
    have hx' : (raise P).label {v} = some (raiseLabel x) := congrArg (Option.map raiseLabel) hx
    have hc' : c + 1 ≤ (raiseLabel x).1 := Nat.succ_le_succ hc
    rcases h' with ⟨hn, ho, he⟩ | ⟨i, y, ε, S, rfl, hS, ho, hε, h0, he⟩
    · refine ⟨o, hx', hc', Or.inl ⟨congrArg Fin.succ hn, fun h => ho (Nat.succ_injective h), ?_⟩⟩
      rw [link_raise]
      have := equivalent_raise.2 he
      rw [← joinSphere_raise] at this
      exact this
    · have hE : ∀ {o' S'}, joinSphere (c + 1) ⟨i.castSucc, y⟩ o S =
          joinSphere (c + 1) ⟨i.castSucc, y⟩ o' S' →
          Equivalent ((raise P).link v)
            (joinSphere (c + 1 + 1) ⟨i.succ.castSucc, y⟩ o' (raise S')) := fun h => by
        rw [link_raise]
        have := equivalent_raise.2 he
        rw [h, ← joinSphere_raise] at this
        exact this
      rcases Int.units_eq_one_or ε with rfl | rfl
      · exact ⟨o, hx', hc', Or.inr ⟨i.succ, y, 1, raise S, rfl, (h i y 1 S).1 hS,
          fun h => ho (Nat.succ_injective h), fun _ => rfl, fun h => absurd h (Nat.succ_ne_zero _),
          hE rfl⟩⟩
      · have hi : (i : ℕ) = 0 := Nat.eq_zero_of_not_pos fun h => absurd (hε h) (by decide)
        obtain rfl := h0 hi
        obtain rfl : c = 0 := Nat.le_zero.1 (hi ▸ hc)
        refine ⟨-1, hx', hc', Or.inr ⟨i.succ, y, 1, raise S.reverse, rfl, ?_,
          fun h => ?_, fun _ => rfl, fun h => absurd h (Nat.succ_ne_zero _), hE ?_⟩⟩
        · have hS' := (h i y (-1) S).1 hS
          obtain ⟨R, hR⟩ := (adj i.succ y 1).exists_rep
          rw [hneg, ← hR] at hS'
          obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS' : Class.mk (raise S) = Class.mk R.reverse)
          rw [← hR, ← reverse_raise, ← reverse_reverse_eq R]
          exact class_mk_eq_mk_iff.2 ⟨e.reverse⟩
        · exact ho (Nat.succ_injective h)
        · rw [joinSphere_neg_of_eq _ (by simp [hi]), reverse_reverse_eq]

end Raise

section Tail

variable {n : ℕ}

/-- Complexes with the bulk label only, in two dimensions and two shifts that differ by the same
number, are isomorphic together when they have the same simplices and signs. -/
theorem equivalent_of_bulk {n' c c' : ℕ} (hc : n + c' = n' + c)
    {P Q : StratifiedComplex (bulkLabels.{u} n) c}
    {P' Q' : StratifiedComplex (bulkLabels.{u} n') c'}
    (hP : P.faces = P'.faces) (hQ : Q.faces = Q'.faces)
    (hPo : ∀ s, P.IsTop s → P'.IsTop s → P.orient s = P'.orient s)
    (hQo : ∀ s, Q.IsTop s → Q'.IsTop s → Q.orient s = Q'.orient s) (h : Equivalent P' Q') :
    Equivalent P Q := by
  have hlab : ∀ {m c : ℕ} {R : StratifiedComplex (bulkLabels.{u} m) c} {s : Finset ℕ},
      s ∈ R.faces → R.label s = some ⟨Fin.last m, ⟨⟨⟩, rfl⟩⟩ := fun {m c R s} hs => by
    obtain ⟨⟨i, ⟨⟨⟩, rfl⟩⟩, hx⟩ := Option.isSome_iff_exists.1 hs
    exact hx
  have htop : ∀ {R : StratifiedComplex (bulkLabels.{u} n) c}
      {R' : StratifiedComplex (bulkLabels.{u} n') c'}, R.faces = R'.faces → ∀ s,
      R.IsTop s → R'.IsTop s := fun {R R'} hR s hs => by
    have hf := hs.mem_faces
    obtain ⟨x, hx, hd⟩ := hs
    obtain rfl := Option.some_inj.1 ((hlab hf).symm.trans hx)
    exact ⟨_, hlab (hR ▸ hf), by simp only [Fin.val_last] at hd ⊢; omega⟩
  exact h.map fun e => isoOfFaces e hP hQ
    (fun s hs t ht _ => (hlab (hQ ▸ ht)).trans (hlab (hP ▸ hs)).symm)
    (fun s hs => ⟨htop hP s hs, hPo s hs (htop hP s hs)⟩)
    fun s hs => ⟨htop hQ s hs, hQo s hs (htop hQ s hs)⟩

/-- The underlying manifold is a sphere exactly when that of the raised complex is. -/
theorem equivalent_underlying_raise_iff {L : Fin (n + 2) → Type u} {c : ℕ} {o : ℤˣ}
    {P : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c} :
    Equivalent (raise P).underlying (joinSphere (c + 1) ⟨Fin.last (n + 1), ⟨⟨⟩, rfl⟩⟩ o
        (StratifiedComplex.empty (bulkLabels.{u} (n + 1)) (n + 1 + 1))) ↔
      Equivalent P.underlying (joinSphere c ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o
        (StratifiedComplex.empty (bulkLabels.{u} n) (n + 1))) := by
  have hP : (raise P).underlying.faces = P.underlying.faces := by
    ext s
    simp [mem_faces, underlying, raise]
  have hQ : (joinSphere (c + 1) ⟨Fin.last (n + 1), ⟨⟨⟩, rfl⟩⟩ o
      (StratifiedComplex.empty (bulkLabels.{u} (n + 1)) (n + 1 + 1))).faces =
        (joinSphere c ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o
          (StratifiedComplex.empty (bulkLabels.{u} n) (n + 1))).faces := by
    ext s
    simp only [mem_faces, joinSphere, joinLabel, StratifiedComplex.empty, Fin.val_last,
      Nat.add_sub_add_right, Nat.add_lt_add_iff_right]
    split_ifs <;> rfl
  constructor
  · refine equivalent_of_bulk (by omega) hP.symm hQ.symm
      (fun s hs hs' => (if_pos hs).trans (if_pos hs').symm) fun s hs hs' => ?_
    refine (if_pos hs).trans (Eq.trans ?_ (if_pos hs').symm)
    simp [StratifiedComplex.empty]
  · refine equivalent_of_bulk (by omega) hP hQ
      (fun s hs hs' => (if_pos hs).trans (if_pos hs').symm) fun s hs hs' => ?_
    refine (if_pos hs).trans (Eq.trans ?_ (if_pos hs').symm)
    simp [StratifiedComplex.empty]

/-- The lowered representative of the class around a stratum of positive index. -/
def tailSphere (D : DefectData.{u} (n + 1)) (i : Fin n) (y : D.Label i.castSucc.succ) (ε : ℤˣ) :
    StratifiedComplex (fun j : Fin (n + 1) => D.Label j.succ) (i + 1) :=
  (exists_raise_eq (Quot.out (D.adjacency i.succ y ε))).choose

theorem mk_eq_mk_tailSphere_iff (D : DefectData.{u} (n + 1)) {i : Fin n}
    {y : D.Label i.castSucc.succ} {ε : ℤˣ}
    {S : StratifiedComplex (fun j : Fin (n + 1) => D.Label j.succ) (i + 1)} :
    Class.mk S = Class.mk (tailSphere D i y ε) ↔ Class.mk (raise S) = D.adjacency i.succ y ε := by
  rw [class_mk_eq_mk_iff, ← equivalent_raise, ← class_mk_eq_mk_iff, tailSphere,
    (exists_raise_eq (Quot.out (D.adjacency i.succ y ε))).choose_spec]
  exact Eq.congr_right (Quot.out_eq _)

/-- Defect data without the labels of index `0`, all other indices lowered by one. -/
def tail (D : DefectData.{u} (n + 1)) : DefectData.{u} n where
  Label i := D.Label i.succ
  adjacency i y ε := Class.mk (tailSphere D i y ε)
  adjacency_neg i y := by
    refine ((mk_eq_mk_tailSphere_iff D).2 ?_).symm
    rw [← reverse_raise]
    exact (congrArg Class.reverse ((mk_eq_mk_tailSphere_iff D).1 rfl)).trans
      (D.adjacency_neg i.succ y).symm
  exists_isDefectSphere i y ε := by
    obtain ⟨S, hS, hm, o, he⟩ := D.exists_isDefectSphere i.succ y ε
    obtain ⟨S, rfl⟩ := exists_raise_eq S
    exact ⟨S, (mk_eq_mk_tailSphere_iff D).2 hS, fun v hv => (isModelledAt_raise_iff
      (fun i y ε S => mk_eq_mk_tailSphere_iff D) D.adjacency_neg).1
        (hm v (faces_raise.superset hv)), o, equivalent_underlying_raise_iff.1 he⟩

theorem isModelledAt_tail_iff {D : DefectData.{u} (n + 1)} {c : ℕ}
    {P : StratifiedComplex (tail D).Label c} {v : ℕ} :
    IsModelledAt (tail D).adjacency P v ↔ IsModelledAt D.adjacency (raise P) v :=
  (isModelledAt_raise_iff (fun _ _ _ _ => mk_eq_mk_tailSphere_iff D) D.adjacency_neg).symm

end Tail

end FurtherTheory.PointDefects

end
