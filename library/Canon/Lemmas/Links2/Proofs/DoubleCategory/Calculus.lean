import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SquareTools
import Canon.CategoryTheory.DoubleCategory.Pseudo
import Canon.Lemmas.Links2.Proofs.Strictification.Chains

/-!
# The double category of a calculus of squares

In a calculus of squares of the proofs two edges with a common end, and two squares with a common
side, have a composite, which need not be unique.  When it is, the calculus is a double category.

## Main definitions

* `Published2.Links.DoubleCategory.HasUniqueComposites`: the composites are unique.
* `Published2.Links.DoubleCategory.doubleCategory`: the double category.
-/

universe u

open CategoryTheory Simplicial HigherCat.PointedMorita HigherCat.PointedMorita.SquareData

noncomputable section

namespace Published2.Links.DoubleCategory

open Strictification

/-- In the calculus of squares `C` an arrow between triangles is determined by its two edges, so the
composites of edges and of squares are unique. -/
def HasUniqueComposites (C : SquareCalculus.{u}) : Prop :=
  ∀ ⦃f g : C.Mor 2⦄, C.resM (vtx ![0, 1]) f = C.resM (vtx ![0, 1]) g →
    C.resM (vtx ![1, 2]) f = C.resM (vtx ![1, 2]) g → f = g

variable {C : SquareCalculus.{u}}

/-- Triangles are determined by their edges as well. -/
theorem HasUniqueComposites.ob (hC : HasUniqueComposites C) {x y : C.Ob 2}
    (h₁ : C.res (vtx ![0, 1]) x = C.res (vtx ![0, 1]) y)
    (h₂ : C.res (vtx ![1, 2]) x = C.res (vtx ![1, 2]) y) : x = y := by
  have h := hC (f := C.one x) (g := C.one y) (by rw [C.resM_one, C.resM_one, h₁])
    (by rw [C.resM_one, C.resM_one, h₂])
  rw [← C.src_one x, h, C.src_one]

/-- Arrows of the two faces of a cover that agree on the common face are the faces of an arrow. -/
theorem exists_arrow {a b c n : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌} {δ : ⦋c⦌ ⟶ ⦋b⦌}
    (hc : IsCover θ φ γ δ) (s : C.Mor a) (t : C.Mor b) (h : C.resM γ s = C.resM δ t) :
    ∃ w : C.Mor n, C.resM θ w = s ∧ C.resM φ w = t := by
  obtain ⟨x, hx, hx'⟩ := C.exists_glue hc (C.src s) (C.src t)
    (by rw [← C.src_resM, ← C.src_resM, h])
  obtain ⟨y, hy, hy'⟩ := C.exists_glue hc (C.tgt s) (C.tgt t)
    (by rw [← C.tgt_resM, ← C.tgt_resM, h])
  obtain ⟨w, -, -, hw⟩ := C.exists_lift hc x y s t hx.symm hy.symm hx'.symm hy'.symm h
  exact ⟨w, hw⟩

/-! ### Composites of edges and of squares -/

open Classical in
/-- The composite of two edges; the first of them when they do not meet. -/
def edgeComp (h₁ h₂ : C.Ob 1) : C.Ob 1 :=
  if h : ∃ x : C.Ob 2, C.res (vtx ![0, 1]) x = h₁ ∧ C.res (vtx ![1, 2]) x = h₂ then
    C.res (vtx ![0, 2]) h.choose else h₁

open Classical in
/-- The composite of two squares next to each other; the first of them when they do not meet. -/
def sqComp (s t : C.Mor 1) : C.Mor 1 :=
  if h : ∃ w : C.Mor 2, C.resM (vtx ![0, 1]) w = s ∧ C.resM (vtx ![1, 2]) w = t then
    C.resM (vtx ![0, 2]) h.choose else s

section

variable (hC : HasUniqueComposites C) {s t r : C.Mor 1}
  (h : C.resM (vtx (m := 0) ![1]) s = C.resM (vtx ![0]) t)

include hC

/-- The composite of two edges is the third edge of every triangle on them. -/
theorem edgeComp_eq {h₁ h₂ : C.Ob 1} {x : C.Ob 2} (hx : C.res (vtx ![0, 1]) x = h₁)
    (hx' : C.res (vtx ![1, 2]) x = h₂) : edgeComp h₁ h₂ = C.res (vtx ![0, 2]) x := by
  have h : ∃ x : C.Ob 2, C.res (vtx ![0, 1]) x = h₁ ∧ C.res (vtx ![1, 2]) x = h₂ := ⟨x, hx, hx'⟩
  rw [edgeComp, dif_pos h]
  exact congrArg _ (hC.ob (h.choose_spec.1.trans hx.symm) (h.choose_spec.2.trans hx'.symm))

/-- The composite of two squares is the third edge of every arrow of triangles on them. -/
theorem sqComp_eq {w : C.Mor 2} (hs : C.resM (vtx ![0, 1]) w = s)
    (ht : C.resM (vtx ![1, 2]) w = t) : sqComp s t = C.resM (vtx ![0, 2]) w := by
  have h : ∃ w : C.Mor 2, C.resM (vtx ![0, 1]) w = s ∧ C.resM (vtx ![1, 2]) w = t := ⟨w, hs, ht⟩
  rw [sqComp, dif_pos h]
  exact congrArg _ (hC (h.choose_spec.1.trans hs.symm) (h.choose_spec.2.trans ht.symm))

/-- The composite of identity squares. -/
theorem sqComp_one {h₁ h₂ : C.Ob 1} (h : C.res (vtx (m := 0) ![1]) h₁ = C.res (vtx ![0]) h₂) :
    sqComp (C.one h₁) (C.one h₂) = C.one (edgeComp h₁ h₂) := by
  obtain ⟨x, rfl, rfl⟩ := C.exists_glue isCover_two h₁ h₂ h
  rw [sqComp_eq hC (C.resM_one _ x) (C.resM_one _ x), edgeComp_eq hC rfl rfl, C.resM_one]

include h

theorem src_sqComp : C.src (sqComp s t) = edgeComp (C.src s) (C.src t) := by
  obtain ⟨w, rfl, rfl⟩ := exists_arrow isCover_two s t h
  rw [sqComp_eq hC rfl rfl, C.src_resM]
  exact (edgeComp_eq hC (C.src_resM _ w).symm (C.src_resM _ w).symm).symm

theorem tgt_sqComp : C.tgt (sqComp s t) = edgeComp (C.tgt s) (C.tgt t) := by
  obtain ⟨w, rfl, rfl⟩ := exists_arrow isCover_two s t h
  rw [sqComp_eq hC rfl rfl, C.tgt_resM]
  exact (edgeComp_eq hC (C.tgt_resM _ w).symm (C.tgt_resM _ w).symm).symm

theorem resM_zero_sqComp : C.resM (vtx ![0]) (sqComp s t) = C.resM (vtx ![0]) s := by
  obtain ⟨w, rfl, rfl⟩ := exists_arrow isCover_two s t h
  rw [sqComp_eq hC rfl rfl, C.resM_resM, C.resM_resM]
  exact C.resM_congr (by decide) w

theorem resM_one_sqComp : C.resM (vtx ![1]) (sqComp s t) = C.resM (vtx ![1]) t := by
  obtain ⟨w, rfl, rfl⟩ := exists_arrow isCover_two s t h
  rw [sqComp_eq hC rfl rfl, C.resM_resM, C.resM_resM]
  exact C.resM_congr (by decide) w

/-- The two compositions of squares commute. -/
theorem comp_sqComp {s' t' : C.Mor 1} (h' : C.resM (vtx (m := 0) ![1]) s' = C.resM (vtx ![0]) t')
    (ks : C.tgt s = C.src s') (kt : C.tgt t = C.src t')
    (k : C.tgt (sqComp s t) = C.src (sqComp s' t')) :
    C.comp (sqComp s t) (sqComp s' t') k = sqComp (C.comp s s' ks) (C.comp t t' kt) := by
  obtain ⟨w, rfl, rfl⟩ := exists_arrow isCover_two s t h
  obtain ⟨w', rfl, rfl⟩ := exists_arrow isCover_two s' t' h'
  have hw : C.tgt w = C.src w' := hC.ob (by rw [← C.tgt_resM, ← C.src_resM, ks])
    (by rw [← C.tgt_resM, ← C.src_resM, kt])
  rw [sqComp_eq hC (C.resM_comp _ w w' hw) (C.resM_comp _ w w' hw), C.resM_comp _ w w' hw]
  exact C.comp_congr (sqComp_eq hC rfl rfl) (sqComp_eq hC rfl rfl) k

/-- The composition of squares next to each other is associative. -/
theorem sqComp_assoc (h' : C.resM (vtx (m := 0) ![1]) t = C.resM (vtx ![0]) r) :
    sqComp (sqComp s t) r = sqComp s (sqComp t r) := by
  obtain ⟨v, rfl, rfl⟩ := exists_arrow isCover_two t r h'
  have hc : IsCover (n := 3) (vtx (m := 1) ![0, 1]) (vtx (m := 2) ![1, 2, 3]) (vtx (m := 0) ![1])
      (vtx (m := 0) ![0]) :=
    isCover_interval' 1 0 2 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
  obtain ⟨w, rfl, rfl⟩ := exists_arrow hc s v (by
    rw [h, C.resM_resM]
    exact C.resM_congr (by decide) v)
  have hr {θ θ' : ⦋1⦌ ⟶ ⦋2⦌} {φ φ' : ⦋2⦌ ⟶ ⦋3⦌} (e : θ ≫ φ = θ' ≫ φ') :
      C.resM θ (C.resM φ w) = C.resM θ' (C.resM φ' w) := by
    rw [C.resM_resM, C.resM_resM, e]
  rw [sqComp_eq hC (w := C.resM (vtx ![0, 1, 2]) w) (C.resM_resM_eq _ _ (by decide) w)
      (hr (by decide)),
    sqComp_eq hC (w := C.resM (vtx ![1, 2, 3]) w) rfl rfl,
    sqComp_eq hC (w := C.resM (vtx ![0, 2, 3]) w) (hr (by decide)) (hr (by decide)),
    sqComp_eq hC (w := C.resM (vtx ![0, 1, 3]) w) (C.resM_resM_eq _ _ (by decide) w)
      (hr (by decide))]
  exact hr (by decide)

end

section

variable (hC : HasUniqueComposites C)

include hC

/-- The degenerate square on the first side is a unit. -/
theorem degM_sqComp (s : C.Mor 1) : sqComp (C.degM 1 (C.resM (vtx ![0]) s)) s = s := by
  rw [sqComp_eq hC (w := C.resM (vtx ![0, 0, 1]) s), C.resM_resM]
  · exact (C.resM_congr (by decide) s).trans (C.resM_vtx_id s)
  · rw [C.resM_resM]
    exact C.resM_eq_degM _ _ (by decide) s
  · rw [C.resM_resM]
    exact (C.resM_congr (by decide) s).trans (C.resM_vtx_id s)

/-- The degenerate square on the second side is a unit. -/
theorem sqComp_degM (s : C.Mor 1) : sqComp s (C.degM 1 (C.resM (vtx ![1]) s)) = s := by
  rw [sqComp_eq hC (w := C.resM (vtx ![0, 1, 1]) s), C.resM_resM]
  · exact (C.resM_congr (by decide) s).trans (C.resM_vtx_id s)
  · rw [C.resM_resM]
    exact (C.resM_congr (by decide) s).trans (C.resM_vtx_id s)
  · rw [C.resM_resM]
    exact C.resM_eq_degM _ _ (by decide) s

end

section

variable (hC : HasUniqueComposites C) {h₁ h₂ h₃ : C.Ob 1}
  (h : C.res (vtx (m := 0) ![1]) h₁ = C.res (vtx ![0]) h₂)

include hC

theorem edgeComp_deg (h₁ : C.Ob 1) : edgeComp h₁ (C.deg 1 (C.res (vtx ![1]) h₁)) = h₁ := by
  have e := sqComp_degM hC (C.one h₁)
  rw [C.resM_one, C.degM_one, sqComp_one hC (by rw [C.res_deg, C.deg_zero])] at e
  simpa only [C.src_one] using congrArg C.src e

theorem deg_edgeComp (h₁ : C.Ob 1) : edgeComp (C.deg 1 (C.res (vtx ![0]) h₁)) h₁ = h₁ := by
  have e := degM_sqComp hC (C.one h₁)
  rw [C.resM_one, C.degM_one, sqComp_one hC (by rw [C.res_deg, C.deg_zero])] at e
  simpa only [C.src_one] using congrArg C.src e

include h

theorem res_zero_edgeComp : C.res (vtx ![0]) (edgeComp h₁ h₂) = C.res (vtx ![0]) h₁ := by
  have e := resM_zero_sqComp hC (s := C.one h₁) (t := C.one h₂) (by rw [C.resM_one, C.resM_one, h])
  rw [sqComp_one hC h, C.resM_one, C.resM_one] at e
  simpa only [C.src_one] using congrArg C.src e

theorem res_one_edgeComp : C.res (vtx ![1]) (edgeComp h₁ h₂) = C.res (vtx ![1]) h₂ := by
  have e := resM_one_sqComp hC (s := C.one h₁) (t := C.one h₂) (by rw [C.resM_one, C.resM_one, h])
  rw [sqComp_one hC h, C.resM_one, C.resM_one] at e
  simpa only [C.src_one] using congrArg C.src e

theorem edgeComp_assoc (h' : C.res (vtx (m := 0) ![1]) h₂ = C.res (vtx ![0]) h₃) :
    edgeComp (edgeComp h₁ h₂) h₃ = edgeComp h₁ (edgeComp h₂ h₃) := by
  have e := sqComp_assoc hC (s := C.one h₁) (t := C.one h₂) (r := C.one h₃)
    (by rw [C.resM_one, C.resM_one, h]) (by rw [C.resM_one, C.resM_one, h'])
  rw [sqComp_one hC h, sqComp_one hC h', sqComp_one hC ((res_one_edgeComp hC h).trans h'),
    sqComp_one hC (h.trans (res_zero_edgeComp hC h').symm)] at e
  simpa only [C.src_one] using congrArg C.src e

end

/-! ### The double category -/

/-- An edge between two points. -/
abbrev Edge (a b : Chain C.toSquareData 0) : Type u :=
  {h : C.Ob 1 // C.res (vtx ![0]) h = a.val ∧ C.res (vtx ![1]) h = b.val}

/-- A square between two edges. -/
abbrev Square {a b c d : Chain C.toSquareData 0} (M : Edge a b) (N : Edge c d) : Type u :=
  {s : C.Mor 1 // C.src s = M.1 ∧ C.tgt s = N.1}

namespace Edge

variable {a b c d : Chain C.toSquareData 0}

/-- The degenerate edge at a point. -/
def unit (a : Chain C.toSquareData 0) : Edge a a :=
  ⟨C.deg 1 a.val, (C.res_deg _ _).trans (C.deg_zero _), (C.res_deg _ _).trans (C.deg_zero _)⟩

/-- The composite of two edges with a common end. -/
def comp (hC : HasUniqueComposites C) (M : Edge b c) (N : Edge a b) : Edge a c :=
  ⟨edgeComp N.1 M.1, (res_zero_edgeComp hC (N.2.2.trans M.2.1.symm)).trans N.2.1,
    (res_one_edgeComp hC (N.2.2.trans M.2.1.symm)).trans M.2.2⟩

variable (hC : HasUniqueComposites C)

theorem comp_assoc (M : Edge c d) (N : Edge b c) (P : Edge a b) :
    ((M.comp hC N).comp hC P).1 = (M.comp hC (N.comp hC P)).1 :=
  (edgeComp_assoc hC (P.2.2.trans N.2.1.symm) (N.2.2.trans M.2.1.symm)).symm

theorem unit_comp (M : Edge a b) : ((unit b).comp hC M).1 = M.1 :=
  (congrArg (fun x => edgeComp M.1 (C.deg 1 x)) M.2.2.symm).trans (edgeComp_deg hC M.1)

theorem comp_unit (M : Edge a b) : (M.comp hC (unit a)).1 = M.1 :=
  (congrArg (fun x => edgeComp (C.deg 1 x) M.1) M.2.1.symm).trans (deg_edgeComp hC M.1)

end Edge

namespace Square

variable {a b c d e f : Chain C.toSquareData 0} {M : Edge a b} {N : Edge c d} {P : Edge e f}

/-- The first side of a square. -/
def left (φ : Square M N) : a ⟶ c :=
  ⟨C.resM (vtx ![0]) φ.1, by rw [C.src_resM, φ.2.1, M.2.1], by rw [C.tgt_resM, φ.2.2, N.2.1]⟩

/-- The second side of a square. -/
def right (φ : Square M N) : b ⟶ d :=
  ⟨C.resM (vtx ![1]) φ.1, by rw [C.src_resM, φ.2.1, M.2.2], by rw [C.tgt_resM, φ.2.2, N.2.2]⟩

/-- The composite of two squares with a common edge. -/
def vcomp (φ : Square M N) (ψ : Square N P) : Square M P :=
  ⟨C.comp φ.1 ψ.1 (φ.2.2.trans ψ.2.1.symm), (C.src_comp _ _ _).trans φ.2.1,
    (C.tgt_comp _ _ _).trans ψ.2.2⟩

/-- The identity square between equal edges. -/
def ofEq {M N : Edge a b} (h : M.1 = N.1) : Square M N :=
  ⟨C.one M.1, C.src_one _, (C.tgt_one _).trans h⟩

/-- Identity squares between the same edges are equal. -/
theorem eq_of_isOne {φ ψ : Square M N} (hφ : C.IsOne φ.1) (hψ : C.IsOne ψ.1) : φ = ψ :=
  Subtype.ext (hφ.eq hψ (φ.2.2.trans ψ.2.2.symm))

theorem isOne_vcomp {φ : Square M N} {ψ : Square N P} (hφ : C.IsOne φ.1) (hψ : C.IsOne ψ.1) :
    C.IsOne (vcomp φ ψ).1 :=
  (congrArg C.IsOne (hφ.comp_left _)).mpr hψ

theorem left_ofEq {M N : Edge a b} (h : M.1 = N.1) : (ofEq h).left = 𝟙 a :=
  Chain.hom_ext ((C.resM_one _ _).trans (congrArg C.one M.2.1))

theorem right_ofEq {M N : Edge a b} (h : M.1 = N.1) : (ofEq h).right = 𝟙 b :=
  Chain.hom_ext ((C.resM_one _ _).trans (congrArg C.one M.2.2))

/-- An identity square can be left out before a square. -/
theorem ofEq_vcomp {M M' : Edge a b} (h : M.1 = M'.1) (φ : Square M' N) :
    (vcomp (ofEq h) φ).1 = φ.1 :=
  (C.comp_congr (congrArg C.one (h.trans φ.2.1.symm)) rfl _).trans (C.one_comp' _)

/-- An identity square can be left out after a square. -/
theorem vcomp_ofEq {N N' : Edge c d} (φ : Square M N) (h : N.1 = N'.1) :
    (vcomp φ (ofEq h)).1 = φ.1 :=
  (C.comp_congr rfl (congrArg C.one φ.2.2.symm) _).trans (C.comp_one' _)

section

variable (hC : HasUniqueComposites C) {a' b' c' : Chain C.toSquareData 0} {M : Edge b c}
  {M' : Edge b' c'} {N : Edge a b} {N' : Edge a' b'}

theorem meet {φ : Square M M'} {ψ : Square N N'} (h : φ.left = ψ.right) :
    C.resM (vtx ![1]) ψ.1 = C.resM (vtx ![0]) φ.1 :=
  (congrArg Chain.Hom.val h).symm

/-- The composite of two squares with a common side. -/
def hcomp (φ : Square M M') (ψ : Square N N') (h : φ.left = ψ.right) :
    Square (M.comp hC N) (M'.comp hC N') :=
  ⟨sqComp ψ.1 φ.1, (src_sqComp hC (meet h)).trans (congrArg₂ edgeComp ψ.2.1 φ.2.1),
    (tgt_sqComp hC (meet h)).trans (congrArg₂ edgeComp ψ.2.2 φ.2.2)⟩

/-- A composite of identity squares is an identity square. -/
theorem isOne_hcomp {φ : Square M M'} {ψ : Square N N'} (h : φ.left = ψ.right) (hφ : C.IsOne φ.1)
    (hψ : C.IsOne ψ.1) : C.IsOne (hcomp hC φ ψ h).1 := by
  have e : sqComp ψ.1 φ.1 = sqComp (C.one N.1) (C.one M.1) :=
    congrArg₂ sqComp (hψ.trans (congrArg C.one ψ.2.1)) (hφ.trans (congrArg C.one φ.2.1))
  exact .of_eq (e.trans (sqComp_one hC (N.2.2.trans M.2.1.symm)))

end

end Square

/-- The double category of a calculus of squares with unique composites: the objects and the
vertical arrows are those of the calculus, the horizontal arrows are its edges. -/
def doubleCategory (hC : HasUniqueComposites C) :
    PseudoDoubleCategory.{u} (Chain C.toSquareData 0) where
  Hor := Edge
  Sq := Square
  left := Square.left
  right := Square.right
  vid M := .ofEq rfl
  vcomp := Square.vcomp
  left_vid M := Square.left_ofEq rfl
  right_vid M := Square.right_ofEq rfl
  left_vcomp φ ψ := Chain.hom_ext (C.resM_comp _ _ _ _)
  right_vcomp φ ψ := Chain.hom_ext (C.resM_comp _ _ _ _)
  vid_vcomp φ := Subtype.ext (Square.ofEq_vcomp rfl φ)
  vcomp_vid φ := Subtype.ext (Square.vcomp_ofEq φ rfl)
  vcomp_assoc φ ψ χ := Subtype.ext (C.assoc _ _ _ _ _)
  hId := Edge.unit
  hIdSq f := ⟨C.degM 1 f.val, (C.src_degM _).trans (congrArg _ f.src_val),
    (C.tgt_degM _).trans (congrArg _ f.tgt_val)⟩
  left_hIdSq f := Chain.hom_ext ((C.resM_degM _ _).trans (C.degM_zero _))
  right_hIdSq f := Chain.hom_ext ((C.resM_degM _ _).trans (C.degM_zero _))
  hIdSq_id a := Subtype.ext (C.degM_one _)
  hIdSq_comp f g := Subtype.ext (C.resM_comp _ _ _ _)
  hComp := Edge.comp hC
  hCompSq := Square.hcomp hC
  left_hCompSq φ ψ h := Chain.hom_ext (resM_zero_sqComp hC (Square.meet h))
  right_hCompSq φ ψ h := Chain.hom_ext (resM_one_sqComp hC (Square.meet h))
  hCompSq_vid M N := Subtype.ext (sqComp_one hC (N.2.2.trans M.2.1.symm))
  hCompSq_vcomp φ φ' ψ ψ' h h' := Subtype.ext
    (comp_sqComp hC (Square.meet h) (Square.meet h') _ _ _)
  hAssoc M N P := .ofEq (Edge.comp_assoc hC M N P)
  hAssocInv M N P := .ofEq (Edge.comp_assoc hC M N P).symm
  left_hAssoc M N P := Square.left_ofEq _
  right_hAssoc M N P := Square.right_ofEq _
  left_hAssocInv M N P := Square.left_ofEq _
  right_hAssocInv M N P := Square.right_ofEq _
  hAssoc_hAssocInv M N P := Square.eq_of_isOne
    (Square.isOne_vcomp (isOne_one _) (isOne_one _)) (isOne_one _)
  hAssocInv_hAssoc M N P := Square.eq_of_isOne
    (Square.isOne_vcomp (isOne_one _) (isOne_one _)) (isOne_one _)
  hAssoc_naturality φ ψ χ h₁ h₂ := Subtype.ext (by
    rw [Square.vcomp_ofEq, Square.ofEq_vcomp]
    exact (sqComp_assoc hC (Square.meet h₂) (Square.meet h₁)).symm)
  hLeftUnitor M := .ofEq (Edge.unit_comp hC M)
  hLeftUnitorInv M := .ofEq (Edge.unit_comp hC M).symm
  left_hLeftUnitor M := Square.left_ofEq _
  right_hLeftUnitor M := Square.right_ofEq _
  left_hLeftUnitorInv M := Square.left_ofEq _
  right_hLeftUnitorInv M := Square.right_ofEq _
  hLeftUnitor_hLeftUnitorInv M := Square.eq_of_isOne
    (Square.isOne_vcomp (isOne_one _) (isOne_one _)) (isOne_one _)
  hLeftUnitorInv_hLeftUnitor M := Square.eq_of_isOne
    (Square.isOne_vcomp (isOne_one _) (isOne_one _)) (isOne_one _)
  hLeftUnitor_naturality φ := Subtype.ext ((Square.vcomp_ofEq _ _).trans
    ((sqComp_degM hC _).trans (Square.ofEq_vcomp _ _).symm))
  hRightUnitor M := .ofEq (Edge.comp_unit hC M)
  hRightUnitorInv M := .ofEq (Edge.comp_unit hC M).symm
  left_hRightUnitor M := Square.left_ofEq _
  right_hRightUnitor M := Square.right_ofEq _
  left_hRightUnitorInv M := Square.left_ofEq _
  right_hRightUnitorInv M := Square.right_ofEq _
  hRightUnitor_hRightUnitorInv M := Square.eq_of_isOne
    (Square.isOne_vcomp (isOne_one _) (isOne_one _)) (isOne_one _)
  hRightUnitorInv_hRightUnitor M := Square.eq_of_isOne
    (Square.isOne_vcomp (isOne_one _) (isOne_one _)) (isOne_one _)
  hRightUnitor_naturality φ := Subtype.ext ((Square.vcomp_ofEq _ _).trans
    ((degM_sqComp hC _).trans (Square.ofEq_vcomp _ _).symm))
  pentagon M N P Q := Square.eq_of_isOne
    (Square.isOne_vcomp (Square.isOne_hcomp hC _ (isOne_one _) (isOne_one _))
      (Square.isOne_vcomp (isOne_one _) (Square.isOne_hcomp hC _ (isOne_one _) (isOne_one _))))
    (Square.isOne_vcomp (isOne_one _) (isOne_one _))
  triangle M N := Square.eq_of_isOne
    (Square.isOne_vcomp (isOne_one _) (Square.isOne_hcomp hC _ (isOne_one _) (isOne_one _)))
    (Square.isOne_hcomp hC _ (isOne_one _) (isOne_one _))

end Published2.Links.DoubleCategory
