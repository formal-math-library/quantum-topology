/-
The webs of a piece act inside the labels of the piece.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Sheets

/-!
# The webs of a piece act inside its labels

* `FoamCat.FoamPiece.exists_local`: if the web below a piece leaves a sequence around the piece
  non-zero, it only changes the labels of the piece.
-/

open PresentedBicategory

namespace FoamCat

variable {n : ℕ}

/-- A vertex that acts on a sequence containing its incoming edges fits. -/
theorem Vertex.fits_of_act (v : Vertex) {A B t : List ℕ}
    (h : webAct n (v.step A.length) (some (A ++ v.input ++ B)) = some t) :
    v.Fits n ∧ t = A ++ v.output ++ B := by
  suffices hv : v.Fits n from ⟨hv, Option.some.inj (h.symm.trans (hv.act A B))⟩
  simp only [webAct, Option.bind_some] at h
  cases v with
  | merge a b =>
    simp only [Vertex.step, Vertex.input, WebStep.apply] at h
    induction A generalizing t with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.length_nil, WebStep.mergeLabels] at h
      by_contra hn
      simp only [Vertex.Fits] at hn
      simp [hn] at h
    | cons c A ih =>
      simp only [List.cons_append, List.length_cons, WebStep.mergeLabels,
        Option.map_eq_some_iff] at h
      obtain ⟨t', ht, -⟩ := h
      exact ih ht
  | split a b =>
    simp only [Vertex.step, Vertex.input, WebStep.apply] at h
    induction A generalizing t with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.length_nil, WebStep.splitLabels] at h
      by_contra hn
      rw [if_neg (fun hc => hn ⟨hc.1, by omega⟩)] at h
      simp at h
    | cons c A ih =>
      simp only [List.cons_append, List.length_cons, WebStep.splitLabels,
        Option.map_eq_some_iff] at h
      obtain ⟨t', ht, -⟩ := h
      exact ih ht

/-- A vertex next to a sequence: the first of the two steps of a web of two vertices. -/
theorem Vertex.fits_of_acts {v : Vertex} {l : WebStep} {A B t : List ℕ}
    (h : wordAct (webAct n) [l, v.step A.length] (some (A ++ v.input ++ B)) = some t) :
    v.Fits n ∧ webAct n l (some (A ++ v.output ++ B)) = some t := by
  simp only [wordAct_cons, wordAct_nil] at h
  cases hv : webAct n (v.step A.length) (some (A ++ v.input ++ B)) with
  | none =>
    rw [hv] at h
    simp at h
  | some r =>
    obtain ⟨hf, rfl⟩ := v.fits_of_act hv
    exact ⟨hf, by rwa [hv] at h⟩

/-- Two vertices, the upper one on the output of the lower one. -/
theorem exists_local_two {u v : Vertex} {a b a' b' : List ℕ} {A B t s : List ℕ}
    (hs : s = a ++ v.input ++ b) (hmid : a ++ v.output ++ b = a' ++ u.input ++ b')
    (h : wordAct (webAct n) [u.step (A ++ a').length, v.step (A ++ a).length]
      (some (A ++ s ++ B)) = some t) :
    ∃ p, wordAct (webAct n) [u.step a'.length, v.step a.length] (some s) = some p ∧
      t = A ++ p ++ B := by
  subst hs
  rw [show A ++ (a ++ v.input ++ b) ++ B = (A ++ a) ++ v.input ++ (b ++ B) by simp] at h
  obtain ⟨hv, hu⟩ := Vertex.fits_of_acts h
  have e : (A ++ a) ++ v.output ++ (b ++ B) = (A ++ a') ++ u.input ++ (b' ++ B) := by
    have := congrArg (fun l => A ++ l ++ B) hmid
    simpa using this
  rw [e] at hu
  obtain ⟨hu', rfl⟩ := u.fits_of_act hu
  refine ⟨a' ++ u.output ++ b', ?_, by simp⟩
  rw [wordAct_cons, wordAct_cons, wordAct_nil, hv.act a b, hmid, hu'.act a' b']

/-- The web below a piece that leaves a sequence around the piece non-zero only changes the
labels of the piece. -/
theorem FoamPiece.exists_local (π : FoamPiece) {A B t : List ℕ}
    (h : wordAct (webAct n) (π.bottom.map (WebStep.shift A.length))
      (some (A ++ π.source ++ B)) = some t) :
    ∃ p, wordAct (webAct n) π.bottom (some π.source) = some p ∧ t = A ++ p ++ B := by
  cases π with
  | dot a j => exact ⟨[a], rfl, (Option.some.inj h).symm⟩
  | cup a b => exact ⟨[a + b], rfl, (Option.some.inj h).symm⟩
  | zip a b => exact ⟨[a, b], rfl, (Option.some.inj h).symm⟩
  | cap a b =>
    exact exists_local_two (u := .merge a b) (v := .split a b) (a := []) (b := []) (a' := [])
      (b' := []) rfl rfl (by simpa [FoamPiece.bottom, Vertex.step, WebStep.shift] using h)
  | unzip a b =>
    exact exists_local_two (u := .split a b) (v := .merge a b) (a := []) (b := []) (a' := [])
      (b' := []) rfl rfl (by simpa [FoamPiece.bottom, Vertex.step, WebStep.shift] using h)
  | assoc a b c =>
    exact exists_local_two (u := .split a b) (v := .split (a + b) c) (a := []) (b := []) (a' := [])
      (b' := [c]) rfl rfl (by simpa [FoamPiece.bottom, Vertex.step, WebStep.shift] using h)
  | coassoc a b c =>
    have e : a + b + c = a + (b + c) := Nat.add_assoc a b c
    have h' : wordAct (webAct n) [(Vertex.split b c).step (A ++ [a]).length,
        (Vertex.split a (b + c)).step (A ++ []).length] (some (A ++ [a + (b + c)] ++ B)) =
          some t := by
      simpa [FoamPiece.bottom, FoamPiece.source, Vertex.step, WebStep.shift, e] using h
    simpa [FoamPiece.bottom, FoamPiece.source, Vertex.step, Vertex.input, e] using
      exists_local_two (u := .split b c) (v := .split a (b + c)) (a := []) (b := []) (a' := [a])
        (b' := []) rfl rfl h'
  | interchange u M v =>
    have h' : wordAct (webAct n) [u.step (A ++ []).length, v.step (A ++ (u.input ++ M)).length]
        (some (A ++ (u.input ++ M ++ v.input) ++ B)) = some t := by
      simpa [FoamPiece.bottom, FoamPiece.source, Vertex.shift_step] using h
    simpa [FoamPiece.bottom, FoamPiece.source] using
      exists_local_two (a := u.input ++ M) (b := []) (a' := []) (b' := M ++ v.output) (by simp)
        (by simp) h'
  | interchangeInv u M v =>
    have h' : wordAct (webAct n) [v.step (A ++ (u.output ++ M)).length, u.step (A ++ []).length]
        (some (A ++ (u.input ++ M ++ v.input) ++ B)) = some t := by
      simpa [FoamPiece.bottom, FoamPiece.source, Vertex.shift_step] using h
    simpa [FoamPiece.bottom, FoamPiece.source] using
      exists_local_two (a := []) (b := M ++ v.input) (a' := u.output ++ M) (b' := []) (by simp)
        (by simp) h'

/-- The web above a piece that leaves a sequence around the piece non-zero only changes the
labels of the piece. -/
theorem FoamPiece.exists_local_top (π : FoamPiece) {A B t : List ℕ}
    (h : wordAct (webAct n) (π.top.map (WebStep.shift A.length))
      (some (A ++ π.source ++ B)) = some t) :
    ∃ p, wordAct (webAct n) π.top (some π.source) = some p ∧ t = A ++ p ++ B := by
  cases π with
  | dot a j => exact ⟨[a], rfl, (Option.some.inj h).symm⟩
  | cup a b => exact (FoamPiece.cap a b).exists_local h
  | cap a b => exact ⟨[a + b], rfl, (Option.some.inj h).symm⟩
  | zip a b => exact (FoamPiece.unzip a b).exists_local h
  | unzip a b => exact ⟨[a, b], rfl, (Option.some.inj h).symm⟩
  | assoc a b c => exact (FoamPiece.coassoc a b c).exists_local h
  | coassoc a b c => exact (FoamPiece.assoc a b c).exists_local h
  | interchange u M v => exact (FoamPiece.interchangeInv u M v).exists_local h
  | interchangeInv u M v => exact (FoamPiece.interchange u M v).exists_local h

/-- The webs of a piece in a layer of a diagram act on the labels of the piece and end at the same
labels. -/
theorem FoamGen.exists_local (g : FoamGen) {t : List ℕ}
    (hd : wordAct (webAct n) g.dom g.reg = some t)
    (h : wordAct (webAct n) g.dom g.reg = wordAct (webAct n) g.cod g.reg) :
    ∃ p, wordAct (webAct n) g.piece.bottom (some g.piece.source) = some p ∧
      wordAct (webAct n) g.piece.top (some g.piece.source) = some p ∧
        t = g.left ++ p ++ g.right := by
  obtain ⟨p, hp, rfl⟩ := g.piece.exists_local hd
  obtain ⟨q, hq, e⟩ := g.piece.exists_local_top (h.symm.trans hd)
  obtain rfl : p = q := by simpa using e
  exact ⟨p, hp, hq, rfl⟩

end FoamCat
