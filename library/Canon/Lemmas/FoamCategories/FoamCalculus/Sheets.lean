/-
Foams between identity sheets.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Seams

/-!
# Foams between identity sheets

* `FoamCat.WebStep.exists_vertex_of_apply`: a step that fits a sequence is a vertex in it.
* `FoamCat.sheeted`: a combination of foams with further sheets to its left and to its right.
* `FoamCat.sheeted_mem`: it is a combination of foams between the shifted webs.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {n : ℕ}

/-- A vertex fits when its edges have non-zero labels and a merge stays at most `n`. -/
def Vertex.Fits (n : ℕ) : Vertex → Prop
  | .merge a b => 0 < a ∧ 0 < b ∧ a + b ≤ n
  | .split a b => 0 < a ∧ 0 < b

/-- A vertex fits exactly when it takes its incoming edges to its outgoing ones. -/
theorem Vertex.fits_iff (v : Vertex) :
    v.Fits n ↔ wordAct (webAct n) [v.step 0] (some v.input) = some v.output := by
  cases v with
  | merge a b =>
    simp [Vertex.Fits, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
      WebStep.mergeLabels]
  | split a b =>
    simp [Vertex.Fits, Vertex.step, Vertex.input, Vertex.output, webAct, WebStep.apply,
      WebStep.splitLabels]
    omega

/-- A vertex that fits takes its incoming edges to its outgoing ones inside any sequence. -/
theorem Vertex.Fits.act {v : Vertex} (h : v.Fits n) (A B : List ℕ) :
    webAct n (v.step A.length) (some (A ++ v.input ++ B)) = some (A ++ v.output ++ B) := by
  simpa [Vertex.shift_step] using wordAct_map_shift (v.fits_iff.1 h) A B

/-- The vertex of a step in a sequence is found from its incoming edges. -/
theorem Vertex.vertex_step (v : Vertex) (A B : List ℕ) :
    (v.step A.length).vertex (A ++ v.input ++ B) = v := by
  cases v <;>
    simp [Vertex.step, Vertex.input, WebStep.vertex]

/-- The position of a step of a vertex. -/
@[simp]
theorem Vertex.pos_step (v : Vertex) (p : ℕ) : (v.step p).pos = p := by
  cases v <;> rfl

/-- A step that fits a sequence is a vertex of that sequence. -/
theorem WebStep.exists_vertex_of_apply {l : WebStep} {s t : List ℕ}
    (h : webAct n l (some s) = some t) :
    ∃ (A : List ℕ) (v : Vertex) (B : List ℕ), v.Fits n ∧ l = v.step A.length ∧
      s = A ++ v.input ++ B ∧ t = A ++ v.output ++ B := by
  simp only [webAct, Option.bind_some] at h
  cases l with
  | merge p =>
    simp only [WebStep.apply] at h
    induction p generalizing s t with
    | zero =>
      match s, h with
      | a :: b :: B, h =>
        simp only [WebStep.mergeLabels] at h
        split_ifs at h with hab
        cases h
        exact ⟨[], .merge a b, B, hab, rfl, rfl, rfl⟩
      | [_], h => simp [WebStep.mergeLabels] at h
      | [], h => simp [WebStep.mergeLabels] at h
    | succ p ih =>
      match s, h with
      | c :: s, h =>
        simp only [WebStep.mergeLabels, Option.map_eq_some_iff] at h
        obtain ⟨t', ht, rfl⟩ := h
        obtain ⟨A, v, B, hv, hl, rfl, rfl⟩ := ih ht
        refine ⟨c :: A, v, B, hv, ?_, rfl, rfl⟩
        cases v <;> simp_all [Vertex.step]
      | [], h => simp [WebStep.mergeLabels] at h
  | split p a =>
    simp only [WebStep.apply] at h
    induction p generalizing s t with
    | zero =>
      match s, h with
      | c :: B, h =>
        simp only [WebStep.splitLabels] at h
        split_ifs at h with hac
        cases h
        exact ⟨[], .split a (c - a), B, ⟨hac.1, by omega⟩, rfl,
          by simp [Vertex.input, Nat.add_sub_cancel' hac.2.le], rfl⟩
      | [], h => simp [WebStep.splitLabels] at h
    | succ p ih =>
      match s, h with
      | c :: s, h =>
        simp only [WebStep.splitLabels, Option.map_eq_some_iff] at h
        obtain ⟨t', ht, rfl⟩ := h
        obtain ⟨A, v, B, hv, hl, rfl, rfl⟩ := ih ht
        refine ⟨c :: A, v, B, hv, ?_, rfl, rfl⟩
        cases v <;> simp_all [Vertex.step]
      | [], h => simp [WebStep.splitLabels] at h

/-- The zero object is reached by no web from a sequence that it leaves non-zero. -/
theorem exists_of_wordAct_cons {l : WebStep} {z : List WebStep} {s t : List ℕ}
    (h : wordAct (webAct n) (l :: z) (some s) = some t) :
    ∃ r, wordAct (webAct n) z (some s) = some r ∧ webAct n l (some r) = some t := by
  rw [wordAct_cons] at h
  cases hz : wordAct (webAct n) z (some s) with
  | none => simp [hz] at h
  | some r => exact ⟨r, rfl, hz ▸ h⟩

/-- A composite web that leaves a sequence non-zero does so in two steps. -/
theorem exists_of_wordAct_append {y z : List WebStep} {s t : List ℕ}
    (h : wordAct (webAct n) (y ++ z) (some s) = some t) :
    ∃ r, wordAct (webAct n) z (some s) = some r ∧ wordAct (webAct n) y (some r) = some t := by
  rw [wordAct_append] at h
  cases hz : wordAct (webAct n) z (some s) with
  | none => simp [hz] at h
  | some r => exact ⟨r, rfl, hz ▸ h⟩

/-- Moving a vertex twice. -/
@[simp]
theorem WebStep.shift_shift (l : WebStep) (p q : ℕ) : (l.shift q).shift p = l.shift (p + q) := by
  cases l <;> simp [WebStep.shift, Nat.add_assoc]

/-- Moving vertices twice. -/
@[simp]
theorem WebStep.shift_comp_shift (p q : ℕ) :
    WebStep.shift p ∘ WebStep.shift q = WebStep.shift (p + q) :=
  funext fun l => l.shift_shift p q

/-- Moving a web twice. -/
theorem map_shift_shift (p q : ℕ) (z : List WebStep) :
    (z.map (WebStep.shift q)).map (WebStep.shift p) = z.map (WebStep.shift (p + q)) := by
  simp

/-- A combination of foams with sheets over `L` to its left and over `R` to its right. -/
noncomputable def sheeted (k : Type u) [CommRing k] (L R : List ℕ) :
    FoamCell k →ₐ[k] FoamCell k :=
  FreeAlgebra.lift k fun l => FreeAlgebra.ι k
    (l.1.map (WebStep.shift L.length),
      (⟨L ++ l.2.1.left, l.2.1.piece, l.2.1.right ++ R⟩ : FoamGen),
      l.2.2.map (WebStep.shift L.length))

variable {k : Type u} [CommRing k]

/-- Sheets around a layer. -/
@[simp]
theorem sheeted_ι (L R : List ℕ) (l : Layer WebStep FoamGen) :
    sheeted k L R (FreeAlgebra.ι k l) = FreeAlgebra.ι k
      (l.1.map (WebStep.shift L.length),
        (⟨L ++ l.2.1.left, l.2.1.piece, l.2.1.right ++ R⟩ : FoamGen),
        l.2.2.map (WebStep.shift L.length)) := by
  simp [sheeted]

/-- Sheets around a foam with words on its two sides. -/
theorem sheeted_whisk (L R : List ℕ) (u v : List WebStep) (m : FoamCell k) :
    sheeted k L R (whisk k u v m) = whisk k (u.map (WebStep.shift L.length))
      (v.map (WebStep.shift L.length)) (sheeted k L R m) := by
  have h : (sheeted k L R).comp (whisk k u v) =
      (whisk k (u.map (WebStep.shift L.length)) (v.map (WebStep.shift L.length))).comp
        (sheeted k L R) := by
    apply FreeAlgebra.hom_ext
    funext l
    simp
  exact DFunLike.congr_fun h m

/-- Sheets around a piece. -/
theorem sheeted_pieceCell {L R : List ℕ} (hL : 0 ∉ L) (hR : 0 ∉ R) (L' : List ℕ) (π : FoamPiece)
    (R' : List ℕ) :
    sheeted k L R (pieceCell k L' π R') = pieceCell k (L ++ L') π (R' ++ R) := by
  unfold pieceCell
  split_ifs with h
  · exact map_one _
  · simp [eraseZeros_eq_self hL, eraseZeros_eq_self hR]

/-- A diagram between webs that leave a sequence non-zero is one between more sheets. -/
theorem isDiag_sheeted {d : List (Layer WebStep FoamGen)} {s t : List ℕ} {x y : List WebStep}
    (L R : List ℕ) (hx : wordAct (webAct n) x (some s) = some t)
    (hd : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some s) x y d) :
    IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some (L ++ s ++ R))
      (x.map (WebStep.shift L.length)) (y.map (WebStep.shift L.length))
      (d.map fun l => (l.1.map (WebStep.shift L.length),
        (⟨L ++ l.2.1.left, l.2.1.piece, l.2.1.right ++ R⟩ : FoamGen),
        l.2.2.map (WebStep.shift L.length))) := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    exact isDiag_nil_iff.2 (congrArg _ hd)
  | cons l d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hd
    subst h3
    obtain ⟨r, hr, hur⟩ : ∃ r, wordAct (webAct n) l.2.2 (some s) = some r ∧
        wordAct (webAct n) (l.1 ++ FoamGen.dom l.2.1) (some r) = some t :=
      exists_of_wordAct_append hx
    obtain ⟨r', hr', -⟩ := exists_of_wordAct_append hur
    rw [← h1] at hr
    have hreg : l.2.1.left ++ l.2.1.piece.source ++ l.2.1.right = r := Option.some.inj hr
    subst hreg
    have hdom : wordAct (webAct n) (FoamGen.dom l.2.1) (FoamGen.reg l.2.1) = some r' := hr'
    have hcod : wordAct (webAct n) (FoamGen.cod l.2.1) (FoamGen.reg l.2.1) = some r' :=
      h2.symm.trans hdom
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [wordAct_map_shift h1.symm L R]
      simp [FoamGen.reg, List.append_assoc]
    · have ed := wordAct_map_shift hdom L R
      have ec := wordAct_map_shift hcod L R
      simp only [FoamGen.reg, FoamGen.dom, FoamGen.cod, map_shift_shift, List.length_append,
        List.append_assoc] at ed ec ⊢
      exact ed.trans ec.symm
    · simp [FoamGen.dom]
    · have hx' : wordAct (webAct n) (l.1 ++ FoamGen.cod l.2.1 ++ l.2.2) (some s) = some t := by
        rwa [IsDiag.wordAct_eq (d := l :: d) (show IsDiag (webAct n) FoamGen.reg FoamGen.dom
          FoamGen.cod _ _ y _ from ⟨h1, h2, rfl, h4⟩), ← IsDiag.wordAct_eq h4] at hx
      have e := ih hx' h4
      simpa [FoamGen.cod, List.map_append] using e

/-- Sheets around a combination of foams. -/
theorem sheeted_mem {s t : List ℕ} {x y : List WebStep} {m : FoamCell k} (L R : List ℕ)
    (hx : wordAct (webAct n) x (some s) = some t) (hm : m ∈ foamCells k n (some s) x y) :
    sheeted k L R m ∈ foamCells k n (some (L ++ s ++ R)) (x.map (WebStep.shift L.length))
      (y.map (WebStep.shift L.length)) := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [map_list_prod, List.map_map]
    have e : ((sheeted k L R : FoamCell k → FoamCell k) ∘ FreeAlgebra.ι k) =
        FreeAlgebra.ι k ∘ fun l => (l.1.map (WebStep.shift L.length),
          (⟨L ++ l.2.1.left, l.2.1.piece, l.2.1.right ++ R⟩ : FoamGen),
          l.2.2.map (WebStep.shift L.length)) := funext fun l => sheeted_ι L R l
    rw [e, ← List.map_map]
    exact prod_mem_cells (isDiag_sheeted L R hx hd)
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha


end FoamCat
