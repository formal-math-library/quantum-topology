import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.Filtered.Prism

/-!
# Maps into a left fibration, relative to a boundary

A map `ζ : V ⟶ E` over `S` classifies maps into a left fibration `q : Y ⟶ S` relative to boundaries
`Eb ⊆ E` and `Vb ⊆ V` if, with any parameters, a map given on the boundary of `E` and a map out of
`V` agreeing with it extend to a map out of `E` whose restriction along `ζ` is homotopic over `S`
to the given one relative to the boundary.

This holds for an isomorphism and empty boundaries.  It passes from `ζ₀ : V ⟶ Ef` to a map
`ζ : V ⊗ Δ[1] ⟶ E` which starts at `ζ₀`, is constant over `S` in the interval and sends the end `1`
and the boundary into a part `Eh` along which maps extend to `E`: the difference between the
extension from `Eh` and the given map is a problem for `ζ₀` with one more parameter, and homotopies
over constant homotopies lift from the end `1`.

## Main definitions

* `SSet.MapsClassified`: maps out of `E` relative to its boundary are maps out of `V`.

## Main results

* `SSet.MapsClassified.of_isIso`, `SSet.MapsClassified.prism`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- A simplex of `Δ[n]` lies in the face `{ε}` exactly when it is constant at `ε`. -/
lemma mem_face_singleton_iff {n : ℕ} (ε : Fin (n + 1)) {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj d) :
    x ∈ (stdSimplex.face {ε}).obj d ↔ ∀ l, stdSimplex.asOrderHom x l = ε := by
  obtain ⟨d⟩ := d
  induction d using SimplexCategory.rec with | _ d
  simp [stdSimplex.mem_face_iff]
  rfl

/-- A simplex in the face `{ε}` is the constant one. -/
lemma eq_const_of_mem_face {n : ℕ} {ε : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    {x : (Δ[n] : SSet.{u}).obj d} (hx : x ∈ (stdSimplex.face {ε}).obj d) :
    x = stdSimplex.const n ε d := by
  refine stdSimplex.objEquiv.injective ?_
  ext l : 3
  exact (mem_face_singleton_iff ε x).1 hx l

/-- The boundary of the interval consists of its two vertices. -/
lemma mem_boundary_one_iff_mem_face {d : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u}).obj d) :
    x ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d ↔
      x ∈ (stdSimplex.face {0}).obj d ∨ x ∈ (stdSimplex.face {1}).obj d := by
  rw [mem_face_singleton_iff, mem_face_singleton_iff]
  exact Eventual.Prism.mem_boundary_one_iff x

/-- The constant simplices of the interval at `ε` lie in the face `{ε}`. -/
lemma const_mem_face (ε : Fin 2) (d : SimplexCategoryᵒᵖ) :
    stdSimplex.const.{u} 1 ε d ∈ (stdSimplex.face {ε}).obj d :=
  (mem_face_singleton_iff ε _).2 fun _ ↦ rfl

/-- The two vertices of the interval are disjoint. -/
lemma notMem_face_zero_of_mem_face_one {d : SimplexCategoryᵒᵖ} {x : (Δ[1] : SSet.{u}).obj d}
    (h₁ : x ∈ (stdSimplex.face {1}).obj d) : x ∉ (stdSimplex.face {0}).obj d := fun h₀ ↦
  absurd (((mem_face_singleton_iff _ _).1 h₀ 0).symm.trans ((mem_face_singleton_iff _ _).1 h₁ 0))
    (by decide)

/-- Maps on two simplicial subsets covering the whole, agreeing on their intersection, glue. -/
lemma exists_piecewise {X W : SSet.{u}} (A B : X.Subcomplex)
    (hAB : ∀ d (x : X.obj d), x ∈ A.obj d ∨ x ∈ B.obj d) (f : (A : SSet.{u}) ⟶ W)
    (g : (B : SSet.{u}) ⟶ W)
    (h : ∀ d x (hA : x ∈ A.obj d) (hB : x ∈ B.obj d), f.app d ⟨x, hA⟩ = g.app d ⟨x, hB⟩) :
    ∃ F : X ⟶ W, (∀ d x (hA : x ∈ A.obj d), F.app d x = f.app d ⟨x, hA⟩) ∧
      ∀ d x (hB : x ∈ B.obj d), F.app d x = g.app d ⟨x, hB⟩ := by
  obtain ⟨F, hf, hg⟩ := InfinityCat.exists_glue A B ⊤ (fun d x _ ↦ hAB d x) f g h
  exact ⟨(Subcomplex.topIso X).inv ≫ F, fun d x hA ↦ hf d x (Set.mem_univ _) hA,
    fun d x hB ↦ hg d x (Set.mem_univ _) hB⟩

/-- A left fibration lifts from the end `1`, over a constant homotopy of the base, a homotopy
given by two maps on a simplicial subset of the source. -/
lemma leftFibrations.exists_lift_one_of_pieces {Y S B : SSet.{u}} {q : Y ⟶ S}
    (hq : leftFibrations q) (M : B.Subcomplex) (h : B ⟶ S) (v : B ⟶ Y) (hv : v ≫ q = h)
    (A₁ A₂ : (B ⊗ Δ[1]).Subcomplex)
    (hA : ∀ d (x : (B ⊗ Δ[1]).obj d), x.1 ∈ M.obj d → x ∈ A₁.obj d ∨ x ∈ A₂.obj d)
    (f : (A₁ : SSet.{u}) ⟶ Y) (g : (A₂ : SSet.{u}) ⟶ Y)
    (hf : f ≫ q = A₁.ι ≫ fst B Δ[1] ≫ h) (hg : g ≫ q = A₂.ι ≫ fst B Δ[1] ≫ h)
    (hfg : ∀ d x (h₁ : x ∈ A₁.obj d) (h₂ : x ∈ A₂.obj d), x.1 ∈ M.obj d →
      f.app d ⟨x, h₁⟩ = g.app d ⟨x, h₂⟩)
    (hfv : ∀ d (b : B.obj d), b ∈ M.obj d → ∀ h₁ : (b, stdSimplex.const 1 1 d) ∈ A₁.obj d,
      v.app d b = f.app d ⟨_, h₁⟩)
    (hgv : ∀ d (b : B.obj d), b ∈ M.obj d → ∀ h₂ : (b, stdSimplex.const 1 1 d) ∈ A₂.obj d,
      v.app d b = g.app d ⟨_, h₂⟩) :
    ∃ L : B ⊗ Δ[1] ⟶ Y, L ≫ q = fst B Δ[1] ≫ h ∧
      (∀ d (b : B.obj d), L.app d (b, stdSimplex.const 1 1 d) = v.app d b) ∧
      (∀ d x (h₁ : x ∈ A₁.obj d), x.1 ∈ M.obj d → L.app d x = f.app d ⟨x, h₁⟩) ∧
      ∀ d x (h₂ : x ∈ A₂.obj d), x.1 ∈ M.obj d → L.app d x = g.app d ⟨x, h₂⟩ := by
  let j : (M : SSet.{u}) ⊗ Δ[1] ⟶ B ⊗ Δ[1] := M.ι ▷ Δ[1]
  obtain ⟨u, hu₁, hu₂⟩ := exists_piecewise (A₁.preimage j) (A₂.preimage j)
    (fun d x ↦ hA d _ x.1.2) (A₁.fromPreimage j ≫ f) (A₂.fromPreimage j ≫ g)
    (fun d x h₁ h₂ ↦ hfg d _ h₁ h₂ x.1.2)
  obtain ⟨L, hL, hLu, hL₁⟩ := hq.exists_homotopy_lift_one_of_const M.ι h u v
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      change q.app d (u.app d x) = h.app d x.1.1
      obtain hx | hx := hA d (j.app d x) x.1.2
      · rw [hu₁ d x hx]
        exact congrArg (fun φ : (A₁ : SSet.{u}) ⟶ S ↦ φ.app d _) hf
      · rw [hu₂ d x hx]
        exact congrArg (fun φ : (A₂ : SSet.{u}) ⟶ S ↦ φ.app d _) hg)
    hv
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun b ↦ by
      change v.app d b.1 = u.app d (b, stdSimplex.const 1 1 d)
      obtain hb | hb := hA d (j.app d (b, stdSimplex.const 1 1 d)) b.2
      · rw [hu₁ d _ hb]; exact hfv d _ b.2 hb
      · rw [hu₂ d _ hb]; exact hgv d _ b.2 hb)
  refine ⟨L, hL, fun d b ↦ congrArg (fun φ : B ⟶ Y ↦ φ.app d b) hL₁, fun d x h₁ hx ↦ ?_,
    fun d x h₂ hx ↦ ?_⟩
  · refine (congrArg (fun φ : (M : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (⟨x.1, hx⟩, x.2)) hLu).trans ?_
    exact hu₁ d (⟨x.1, hx⟩, x.2) h₁
  · refine (congrArg (fun φ : (M : SSet.{u}) ⊗ Δ[1] ⟶ Y ↦ φ.app d (⟨x.1, hx⟩, x.2)) hLu).trans ?_
    exact hu₂ d (⟨x.1, hx⟩, x.2) h₂

variable {S Y E V : SSet.{u}}


/-- Maps into `q` out of `E`, with parameters and relative to `Eb`, are up to homotopy maps out of
`V` relative to `Vb`, by restriction along `ζ`. -/
def MapsClassified (q : Y ⟶ S) (π : E ⟶ S) (Eb : E.Subcomplex) (ζ : V ⟶ E)
    (Vb : V.Subcomplex) : Prop :=
  ∀ (Z : SSet.{u}) (Z₀ : Z.Subcomplex) (a : (Eb.unionProd Z₀ : SSet.{u}) ⟶ Y) (c : V ⊗ Z ⟶ Y),
    a ≫ q = (Eb.unionProd Z₀).ι ≫ fst E Z ≫ π → c ≫ q = fst V Z ≫ ζ ≫ π →
    (∀ d (w : (V ⊗ Z).obj d), w ∈ (Vb.unionProd Z₀).obj d →
      ∀ hw : (ζ ▷ Z).app d w ∈ (Eb.unionProd Z₀).obj d, c.app d w = a.app d ⟨_, hw⟩) →
    ∃ f : E ⊗ Z ⟶ Y, f ≫ q = fst E Z ≫ π ∧ (Eb.unionProd Z₀).ι ≫ f = a ∧
      ∃ h : (V ⊗ Z) ⊗ Δ[1] ⟶ Y, h ≫ q = fst _ _ ≫ fst V Z ≫ ζ ≫ π ∧ ι₀ ≫ h = c ∧
        ι₁ ≫ h = (ζ ▷ Z) ≫ f ∧
        ((Vb.unionProd Z₀).ι ▷ Δ[1]) ≫ h = fst _ _ ≫ (Vb.unionProd Z₀).ι ≫ c

namespace MapsClassified

variable {q : Y ⟶ S}

/-- An isomorphism classifies maps relative to empty boundaries. -/
theorem of_isIso (q : Y ⟶ S) (π : E ⟶ S) (ζ : V ⟶ E) [IsIso ζ] :
    MapsClassified q π ⊥ ζ ⊥ := by
  intro Z Z₀ a c _ hc hca
  refine ⟨(inv ζ ▷ Z) ≫ c, by rw [Category.assoc, hc, whiskerRight_fst_assoc,
    IsIso.inv_hom_id_assoc], ?_, fst _ _ ≫ c, by rw [Category.assoc, hc], ι₀_fst_assoc _ c,
    ?_, ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, z⟩, hxz⟩ ↦ ?_
    have e : ζ.app d ((inv ζ).app d x) = x :=
      congrArg (fun φ : E ⟶ E ↦ φ.app d x) (IsIso.inv_hom_id ζ)
    obtain hz | hx := (Subcomplex.mem_unionProd_iff _ _ _).1 hxz
    · refine (hca d ((inv ζ).app d x, z) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hz))
        ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl hz))).trans ?_
      exact congrArg (a.app d) (Subtype.ext (Prod.ext e rfl))
    · exact hx.elim
  · rw [ι₁_fst_assoc, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  · rw [whiskerRight_fst_assoc]

section Prism

variable {π : E ⟶ S} {Eh Ef : E.Subcomplex} {ζ : V ⊗ Δ[1] ⟶ E} {ζ₀ : V ⟶ Ef} {Vb : V.Subcomplex}
  {Z : SSet.{u}} {Z₀ : Z.Subcomplex}

/-- The homotopy in the coordinate of `ζ` between the given map `c`, at the parameter `0`, and an
extension `f₁` from `Eh`, at the parameter `1`. -/
lemma exists_homotopyAlong (hq : leftFibrations q) (hζπ : ζ ≫ π = fst V Δ[1] ≫ ι₀ ≫ ζ ≫ π)
    (f₁ : E ⊗ Z ⟶ Y) (hf₁ : f₁ ≫ q = fst E Z ≫ π) (c : (V ⊗ Δ[1]) ⊗ Z ⟶ Y)
    (hc : c ≫ q = fst _ _ ≫ ζ ≫ π)
    (hcf : ∀ d (w : ((V ⊗ Δ[1]) ⊗ Z).obj d),
      w.2 ∈ Z₀.obj d ∨ w.1.2 ∈ (stdSimplex.face {1}).obj d ∨ w.1.1 ∈ Vb.obj d →
      c.app d w = f₁.app d ((ζ ▷ Z).app d w)) :
    ∃ L : ((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y, L ≫ q = fst _ _ ≫ fst _ _ ≫ fst V Z ≫ ι₀ ≫ ζ ≫ π ∧
      (∀ d (v : V.obj d) (z : Z.obj d) (σ τ : (Δ[1] : SSet.{u}).obj d),
        σ ∈ (stdSimplex.face {0}).obj d → L.app d (((v, z), σ), τ) = c.app d ((v, τ), z)) ∧
      ∀ d (v : V.obj d) (z : Z.obj d) (σ τ : (Δ[1] : SSet.{u}).obj d),
        σ ∈ (stdSimplex.face {1}).obj d ∨ z ∈ Z₀.obj d ∨ τ ∈ (stdSimplex.face {1}).obj d ∨
          v ∈ Vb.obj d →
        L.app d (((v, z), σ), τ) = f₁.app d (ζ.app d (v, τ), z) := by
  let M := (Vb.unionProd Z₀).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let P : ((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (V ⊗ Δ[1]) ⊗ Z :=
    lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ fst _ _ ≫ snd _ _)
  let A₀ : (((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (stdSimplex.face {0}).preimage (fst _ _ ≫ snd _ _)
  let A₁ : (((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).Subcomplex :=
    (stdSimplex.face {1}).preimage (fst _ _ ≫ snd _ _) ⊔
      (Vb.unionProd Z₀).preimage (fst _ _ ≫ fst _ _)
  have hζπ' : ∀ {d} (v : V.obj d) (τ : (Δ[1] : SSet.{u}).obj d),
      π.app d (ζ.app d (v, τ)) = π.app d ((ι₀ ≫ ζ).app d v) := fun {d} v τ ↦
    congrArg (fun φ : V ⊗ Δ[1] ⟶ S ↦ φ.app d (v, τ)) hζπ
  have hM : ∀ d (x : (((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj d), x.1 ∈ M.obj d →
      x ∈ A₀.obj d ∨ x ∈ A₁.obj d := fun d x hx ↦ by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id Or.inl
    · exact Or.inr (Or.inr h)
  obtain ⟨L, hL, hL₁, hLc, hLf⟩ := hq.exists_lift_one_of_pieces M
    (fst _ _ ≫ fst V Z ≫ ι₀ ≫ ζ ≫ π) (ι₁ ≫ P ≫ c)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (congrArg (fun φ : (V ⊗ Δ[1]) ⊗ Z ⟶ S ↦ φ.app d _) hc).trans (hζπ' _ _))
    A₀ A₁ hM (A₀.ι ≫ P ≫ c) (A₁.ι ≫ P ≫ (ζ ▷ Z) ≫ f₁)
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (congrArg (fun φ : (V ⊗ Δ[1]) ⊗ Z ⟶ S ↦ φ.app d _) hc).trans (hζπ' _ _))
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (congrArg (fun φ : E ⊗ Z ⟶ S ↦ φ.app d _) hf₁).trans (hζπ' _ _))
    (fun d x h₀ h₁ _ ↦ by
      obtain h | h := h₁
      · exact absurd h₀ (notMem_face_zero_of_mem_face_one h)
      · exact hcf d _ (((Subcomplex.mem_unionProd_iff _ _ _).1 h).imp id Or.inr))
    (fun d b _ _ ↦ rfl) (fun d b _ _ ↦ hcf d _ (Or.inr (Or.inl (const_mem_face.{u} 1 d))))
  refine ⟨L, hL, fun d v z σ τ hσ ↦ hLc d (((v, z), σ), τ) hσ
    ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl hσ)))), fun d v z σ τ h ↦ ?_⟩
  obtain h | h | h | h := h
  · exact hLf d (((v, z), σ), τ) (Or.inl h) ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inr h))))
  · exact hLf d (((v, z), σ), τ) (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)))
      ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))))
  · rw [eq_const_of_mem_face h]
    exact (hL₁ d ((v, z), σ)).trans (hcf d _ (Or.inr (Or.inl (const_mem_face.{u} 1 d))))
  · exact hLf d (((v, z), σ), τ) (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)))
      ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))))

/-- The homotopy out of `E` from the map to be constructed, at the parameter `0`, to an extension
`f₁` from `Eh`, at the parameter `1`, given on `Ef` by `g`. -/
lemma exists_homotopyOut (hq : leftFibrations q) (f₁ : E ⊗ Z ⟶ Y) (hf₁ : f₁ ≫ q = fst E Z ≫ π)
    (g : (Ef : SSet.{u}) ⊗ (Z ⊗ Δ[1]) ⟶ Y) (hg : g ≫ q = fst _ _ ≫ Ef.ι ≫ π)
    (hgf : ∀ d (e : (Ef : SSet.{u}).obj d) (z : Z.obj d) (σ : (Δ[1] : SSet.{u}).obj d),
      σ ∈ (stdSimplex.face {1}).obj d ∨ z ∈ Z₀.obj d ∨ e.1 ∈ Eh.obj d →
      g.app d (e, z, σ) = f₁.app d (e.1, z)) :
    ∃ Φ : (E ⊗ Z) ⊗ Δ[1] ⟶ Y, Φ ≫ q = fst _ _ ≫ fst E Z ≫ π ∧
      (∀ d x, Φ.app d (x, stdSimplex.const 1 1 d) = f₁.app d x) ∧
      (∀ d (e : (Ef : SSet.{u}).obj d) (z : Z.obj d) (σ : (Δ[1] : SSet.{u}).obj d),
        Φ.app d ((e.1, z), σ) = g.app d (e, z, σ)) ∧
      ∀ d x σ, x ∈ (Eh.unionProd Z₀).obj d → Φ.app d (x, σ) = f₁.app d x := by
  let M := (Eh ⊔ Ef).unionProd Z₀
  let A₁ : ((E ⊗ Z) ⊗ Δ[1] : SSet.{u}).Subcomplex := Ef.preimage (fst _ _ ≫ fst _ _)
  let A₂ : ((E ⊗ Z) ⊗ Δ[1] : SSet.{u}).Subcomplex := (Eh.unionProd Z₀).preimage (fst _ _)
  let k : (A₁ : SSet.{u}) ⟶ (Ef : SSet.{u}) ⊗ (Z ⊗ Δ[1]) :=
    lift (Subcomplex.lift (A₁.ι ≫ fst _ _ ≫ fst _ _) (by rintro d _ ⟨x, rfl⟩; exact x.2))
      (A₁.ι ≫ (snd E Z ▷ Δ[1]))
  have hM : ∀ d (x : ((E ⊗ Z) ⊗ Δ[1] : SSet.{u}).obj d), x.1 ∈ M.obj d →
      x ∈ A₁.obj d ∨ x ∈ A₂.obj d := fun d x hx ↦ by
    obtain h | h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
    · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    · exact Or.inl h
  obtain ⟨Φ, hΦ, hΦ₁, hΦg, hΦf⟩ := hq.exists_lift_one_of_pieces M (fst E Z ≫ π) f₁ hf₁ A₁ A₂ hM
    (k ≫ g) (A₂.ι ≫ fst _ _ ≫ f₁) (by rw [Category.assoc, hg]; rfl)
    (by simp only [Category.assoc, hf₁])
    (fun d x h₁ h₂ _ ↦ hgf d ⟨_, h₁⟩ _ _ (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).1 h₂)))
    (fun d b _ h₁ ↦ (hgf d ⟨_, h₁⟩ _ _ (Or.inl (const_mem_face.{u} 1 d))).symm)
    (fun d b _ _ ↦ rfl)
  refine ⟨Φ, hΦ, hΦ₁, fun d e z σ ↦ hΦg d ((e.1, z), σ) e.2
    ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr e.2))), fun d x σ hx ↦
    hΦf d (x, σ) hx ((Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id Or.inl))⟩

/-- The homotopy along `ζ`, from the three homotopies of the step. -/
lemma exists_homotopy_of_pieces (hq : leftFibrations q) (hζπ : ζ ≫ π = fst V Δ[1] ≫ ι₀ ≫ ζ ≫ π)
    (hζEh : Vb.unionProd (stdSimplex.face {1}) ≤ Eh.preimage ζ) (hζ₀ : ζ₀ ≫ Ef.ι = ι₀ ≫ ζ)
    (f₁ : E ⊗ Z ⟶ Y) (hf₁ : f₁ ≫ q = fst E Z ≫ π) (c : (V ⊗ Δ[1]) ⊗ Z ⟶ Y)
    (hcf : ∀ d (w : ((V ⊗ Δ[1]) ⊗ Z).obj d),
      w.2 ∈ Z₀.obj d ∨ w.1.2 ∈ (stdSimplex.face {1}).obj d ∨ w.1.1 ∈ Vb.obj d →
      c.app d w = f₁.app d ((ζ ▷ Z).app d w))
    (L : ((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y)
    (hL : L ≫ q = fst _ _ ≫ fst _ _ ≫ fst V Z ≫ ι₀ ≫ ζ ≫ π)
    (hLc : ∀ d (v : V.obj d) (z : Z.obj d) (σ τ : (Δ[1] : SSet.{u}).obj d),
      σ ∈ (stdSimplex.face {0}).obj d → L.app d (((v, z), σ), τ) = c.app d ((v, τ), z))
    (hLf : ∀ d (v : V.obj d) (z : Z.obj d) (σ τ : (Δ[1] : SSet.{u}).obj d),
      σ ∈ (stdSimplex.face {1}).obj d ∨ z ∈ Z₀.obj d ∨ τ ∈ (stdSimplex.face {1}).obj d ∨
        v ∈ Vb.obj d →
      L.app d (((v, z), σ), τ) = f₁.app d (ζ.app d (v, τ), z))
    (h₄ : (V ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] ⟶ Y)
    (hh₄ : h₄ ≫ q = fst _ _ ≫ fst _ _ ≫ ζ₀ ≫ Ef.ι ≫ π)
    (h₄₀ : ∀ d (v : V.obj d) (z : Z.obj d) (σ ρ : (Δ[1] : SSet.{u}).obj d),
      ρ ∈ (stdSimplex.face {0}).obj d ∨ σ ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d ∨
        z ∈ Z₀.obj d ∨ v ∈ Vb.obj d →
      h₄.app d ((v, z, σ), ρ) = L.app d (((v, z), σ), stdSimplex.const 1 0 d))
    (Φ : (E ⊗ Z) ⊗ Δ[1] ⟶ Y) (hΦ : Φ ≫ q = fst _ _ ≫ fst E Z ≫ π)
    (hΦ₁ : ∀ d x, Φ.app d (x, stdSimplex.const 1 1 d) = f₁.app d x)
    (hΦf : ∀ d x σ, x ∈ (Eh.unionProd Z₀).obj d → Φ.app d (x, σ) = f₁.app d x)
    (h₄₁ : ∀ d (v : V.obj d) (z : Z.obj d) (σ : (Δ[1] : SSet.{u}).obj d),
      h₄.app d ((v, z, σ), stdSimplex.const 1 1 d) =
        Φ.app d ((ζ.app d (v, stdSimplex.const 1 0 d), z), σ)) :
    ∃ h : ((V ⊗ Δ[1]) ⊗ Z) ⊗ Δ[1] ⟶ Y, h ≫ q = fst _ _ ≫ fst _ _ ≫ ζ ≫ π ∧ ι₀ ≫ h = c ∧
      ι₁ ≫ h = (ζ ▷ Z) ≫ ι₀ ≫ Φ ∧
      (((Vb.unionProd ∂Δ[1]).unionProd Z₀).ι ▷ Δ[1]) ≫ h =
        fst _ _ ≫ ((Vb.unionProd ∂Δ[1]).unionProd Z₀).ι ≫ c := by
  let T : SSet.{u} := ((V ⊗ Δ[1]) ⊗ Z) ⊗ Δ[1]
  let G := (Vb.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).unionProd Z₀
  let M : T.Subcomplex := G.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let pv : T ⊗ Δ[1] ⟶ V := fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ fst _ _
  let pt : T ⊗ Δ[1] ⟶ Δ[1] := fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ snd _ _
  let pz : T ⊗ Δ[1] ⟶ Z := fst _ _ ≫ fst _ _ ≫ snd _ _
  let pr : T ⊗ Δ[1] ⟶ Δ[1] := fst _ _ ≫ snd _ _
  let kh : T ⊗ Δ[1] ⟶ (V ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] := lift (lift pv (lift pz (snd _ _))) pr
  let kL : T ⊗ Δ[1] ⟶ ((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] := lift (lift (lift pv pz) (snd _ _)) pt
  let kΦ : T ⊗ Δ[1] ⟶ (E ⊗ Z) ⊗ Δ[1] := (fst _ _ ≫ (ζ ▷ Z)) ▷ Δ[1]
  let A : (T ⊗ Δ[1]).Subcomplex := (stdSimplex.face {0}).preimage pt
  let C : (T ⊗ Δ[1]).Subcomplex := (stdSimplex.face {0}).preimage pr
  let D : (T ⊗ Δ[1]).Subcomplex := (stdSimplex.face {1}).preimage pr ⊔
    ((Vb.unionProd (stdSimplex.face {1})).unionProd Z₀).preimage (fst _ _ ≫ fst _ _)
  have hζπ' : ∀ {d} (v : V.obj d) (τ : (Δ[1] : SSet.{u}).obj d),
      π.app d (ζ.app d (v, τ)) = π.app d (ζ.app d (v, stdSimplex.const 1 0 d)) := fun {d} v τ ↦
    congrArg (fun φ : V ⊗ Δ[1] ⟶ S ↦ φ.app d (v, τ)) hζπ
  have hrest : ∀ d (x : (T ⊗ Δ[1]).obj d),
      x.1.1 ∈ ((Vb.unionProd (stdSimplex.face {1})).unionProd Z₀).obj d →
      (x.1.1.2 ∈ Z₀.obj d ∨ x.1.1.1.2 ∈ (stdSimplex.face {1}).obj d ∨ x.1.1.1.1 ∈ Vb.obj d) ∧
        L.app d (kL.app d x) = f₁.app d ((ζ ▷ Z).app d x.1.1) ∧
        Φ.app d (kΦ.app d x) = f₁.app d ((ζ ▷ Z).app d x.1.1) := fun d x hx ↦ by
    have h := ((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id
      (Subcomplex.mem_unionProd_iff _ _ _).1
    exact ⟨h, hLf d _ _ _ _ (Or.inr h), hΦf d _ _ ((Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id fun h ↦ hζEh d h))⟩
  -- the part with parameter `0` or `1` in the last coordinate, or in the boundary
  obtain ⟨F, hFC, hFD⟩ := InfinityCat.exists_glue C D (C ⊔ D) le_rfl (C.ι ≫ kL ≫ L) (D.ι ≫ kΦ ≫ Φ)
    (fun d x hC hD ↦ by
      obtain h | h := hD
      · exact absurd hC (notMem_face_zero_of_mem_face_one h)
      · exact (hrest d x h).2.1.trans (hrest d x h).2.2.symm)
  have hF : F ≫ q = (C ⊔ D).ι ≫ fst _ _ ≫ fst _ _ ≫ fst _ _ ≫ ζ ≫ π :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, hCD⟩ ↦ by
      change q.app d (F.app d ⟨x, hCD⟩) = π.app d (ζ.app d x.1.1.1)
      obtain hx | hx := hCD
      · refine (congrArg (q.app d) (hFC d x _ hx)).trans ?_
        exact (congrArg (fun φ : ((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ S ↦ φ.app d _) hL).trans
          (hζπ' _ _).symm
      · refine (congrArg (q.app d) (hFD d x _ hx)).trans ?_
        exact congrArg (fun φ : (E ⊗ Z) ⊗ Δ[1] ⟶ S ↦ φ.app d _) hΦ
  have hM : ∀ d (x : (T ⊗ Δ[1]).obj d), x.1 ∈ M.obj d → x ∈ A.obj d ∨ x ∈ (C ⊔ D).obj d :=
    fun d x hx ↦ by
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
      · exact Or.inr (((mem_boundary_one_iff_mem_face _).1 h).imp id Or.inl)
      · obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h
        · exact Or.inr (Or.inr (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))))
        · obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h
          · obtain h | h := (mem_boundary_one_iff_mem_face _).1 h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2
                (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))))))
          · exact Or.inr (Or.inr (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2
              (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))))))
  have hAF : ∀ d (x : (T ⊗ Δ[1]).obj d), x ∈ A.obj d → ∀ hCD : x ∈ (C ⊔ D).obj d,
      h₄.app d (kh.app d x) = F.app d ⟨x, hCD⟩ := fun d x hA hCD ↦ by
    have eA : ∀ σ, L.app d (((pv.app d x, pz.app d x), σ), stdSimplex.const 1 0 d) =
        L.app d (((pv.app d x, pz.app d x), σ), pt.app d x) := fun σ ↦
      congrArg (fun τ ↦ L.app d (((pv.app d x, pz.app d x), σ), τ)) (eq_const_of_mem_face hA).symm
    obtain hC | hD := hCD
    · refine ((h₄₀ d _ _ _ _ (Or.inl hC)).trans ?_).trans (hFC d x _ hC).symm
      exact eA _
    · refine Eq.trans ?_ (hFD d x _ hD).symm
      obtain h | h := hD
      · refine (congrArg (fun ρ ↦ h₄.app d ((pv.app d x, pz.app d x, x.2), ρ))
          (eq_const_of_mem_face h)).trans ((h₄₁ d _ _ _).trans ?_)
        exact congrArg (fun τ ↦ Φ.app d ((ζ.app d (pv.app d x, τ), pz.app d x), x.2))
          (eq_const_of_mem_face hA).symm
      · obtain ⟨h', hLx, hΦx⟩ := hrest d x h
        refine (h₄₀ d _ _ _ _ (Or.inr (Or.inr ?_))).trans ((eA _).trans (hLx.trans hΦx.symm))
        exact h'.imp id fun h' ↦ h'.elim
          (fun h₁ ↦ absurd hA (notMem_face_zero_of_mem_face_one h₁)) id
  have hvA : ∀ d (b : T.obj d), (b, stdSimplex.const 1 1 d) ∈ A.obj d →
      f₁.app d ((ζ ▷ Z).app d b.1) = h₄.app d (kh.app d (b, stdSimplex.const 1 1 d)) :=
    fun d b hA ↦ by
      refine Eq.symm ((h₄₀ d _ _ _ _ (Or.inr (Or.inl ?_))).trans ?_)
      · exact (mem_boundary_one_iff_mem_face _).2 (Or.inr (const_mem_face.{u} 1 d))
      · refine (hLf d _ _ _ _ (Or.inl (const_mem_face.{u} 1 d))).trans ?_
        exact congrArg (fun τ ↦ f₁.app d (ζ.app d (b.1.1.1, τ), b.1.2))
          (eq_const_of_mem_face hA).symm
  have hvF : ∀ d (b : T.obj d) (hCD : (b, stdSimplex.const 1 1 d) ∈ (C ⊔ D).obj d),
      f₁.app d ((ζ ▷ Z).app d b.1) = F.app d ⟨_, hCD⟩ := fun d b hCD ↦ by
    obtain hC | hD := hCD
    · exact ((hFC d _ _ hC).trans (hLf d _ _ _ _ (Or.inl (const_mem_face.{u} 1 d)))).symm
    · exact ((hFD d _ _ hD).trans (hΦ₁ d _)).symm
  obtain ⟨W, hW, -, hWA, hWF⟩ := hq.exists_lift_one_of_pieces M (fst _ _ ≫ fst _ _ ≫ ζ ≫ π)
    (fst _ _ ≫ (ζ ▷ Z) ≫ f₁) (by simp only [Category.assoc, hf₁, whiskerRight_fst_assoc])
    A (C ⊔ D) hM (A.ι ≫ kh ≫ h₄) F
    (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      refine (congrArg (fun φ : (V ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] ⟶ S ↦ φ.app d _) hh₄).trans ?_
      exact (congrArg (fun φ : V ⟶ E ↦ π.app d (φ.app d x.1.1.1.1.1)) hζ₀).trans
        (hζπ' _ _).symm)
    hF (fun d x hA hCD _ ↦ hAF d x hA hCD) (fun d b _ hA ↦ hvA d b hA)
    (fun d b _ hCD ↦ hvF d b hCD)
  refine ⟨ι₀ ≫ W, by rw [Category.assoc, hW, ι₀_fst_assoc], ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨v, τ⟩, z⟩ ↦ ?_
    change W.app d ((((v, τ), z), stdSimplex.const 1 0 d), stdSimplex.const 1 0 d) = _
    refine (hWF d ((((v, τ), z), stdSimplex.const 1 0 d), stdSimplex.const 1 0 d)
      (Or.inl (const_mem_face.{u} 0 d)) ((Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d)))))).trans ?_
    exact (hFC d ((((v, τ), z), stdSimplex.const 1 0 d), stdSimplex.const 1 0 d) _
      (const_mem_face.{u} 0 d)).trans (hLc d v z _ τ (const_mem_face.{u} 0 d))
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨v, τ⟩, z⟩ ↦ ?_
    change W.app d ((((v, τ), z), stdSimplex.const 1 1 d), stdSimplex.const 1 0 d) = _
    refine (hWF d ((((v, τ), z), stdSimplex.const 1 1 d), stdSimplex.const 1 0 d)
      (Or.inr (Or.inl (const_mem_face.{u} 1 d)))
      ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((mem_boundary_one_iff_mem_face _).2 (Or.inr (const_mem_face.{u} 1 d)))))).trans ?_
    exact hFD d ((((v, τ), z), stdSimplex.const 1 1 d), stdSimplex.const 1 0 d) _
      (Or.inl (const_mem_face.{u} 1 d))
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨⟨v, τ⟩, z⟩, hx⟩, ρ⟩ ↦ ?_
    change W.app d ((((v, τ), z), ρ), stdSimplex.const 1 0 d) = c.app d ((v, τ), z)
    have hM' : ((((v, τ), z), ρ) : T.obj d) ∈ M.obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hx)
    obtain h | h : τ ∈ (stdSimplex.face {0}).obj d ∨
        ((v, τ), z) ∈ ((Vb.unionProd (stdSimplex.face {1})).unionProd Z₀).obj d := by
      obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      · obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h
        · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id fun h ↦
            (Subcomplex.mem_unionProd_iff _ _ _).2
              (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)))
        · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2
            (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))))
    · refine (hWA d ((((v, τ), z), ρ), stdSimplex.const 1 0 d) h hM').trans ?_
      refine (h₄₀ d v z _ ρ (Or.inr (Or.inl
        ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d)))))).trans ?_
      refine (hLc d v z _ _ (const_mem_face.{u} 0 d)).trans ?_
      exact congrArg (fun τ' ↦ c.app d ((v, τ'), z)) (eq_const_of_mem_face h).symm
    · refine ((hWF d ((((v, τ), z), ρ), stdSimplex.const 1 0 d) (Or.inr (Or.inr h)) hM').trans
        (hFD d _ _ (Or.inr h))).trans ?_
      obtain ⟨h', -, hΦx⟩ := hrest d ((((v, τ), z), ρ), stdSimplex.const 1 0 d) h
      exact hΦx.trans (hcf d ((v, τ), z) h').symm

end Prism

/-- The boundary map of the problem for `ζ₀` left by the extension `f₁` from `Eh`: the given map
at the parameter `0` and `f₁` at the parameter `1` and on the boundary. -/
lemma exists_problemBoundary {π : E ⟶ S} {Eh Ef : E.Subcomplex} {Z : SSet.{u}} (Z₀ : Z.Subcomplex)
    (a : ((Eh ⊔ Ef).unionProd Z₀ : SSet.{u}) ⟶ Y)
    (ha : a ≫ q = ((Eh ⊔ Ef).unionProd Z₀).ι ≫ fst E Z ≫ π)
    (f₁ : E ⊗ Z ⟶ Y) (hf₁ : f₁ ≫ q = fst E Z ≫ π)
    (hf₁a : ∀ d (x : (E ⊗ Z).obj d), x ∈ (Eh.unionProd Z₀).obj d →
      ∀ hx : x ∈ ((Eh ⊔ Ef).unionProd Z₀).obj d, f₁.app d x = a.app d ⟨x, hx⟩) :
    ∃ a' : ((Eh.preimage Ef.ι).unionProd (Z₀.unionProd ∂Δ[1]) : SSet.{u}) ⟶ Y,
      a' ≫ q = ((Eh.preimage Ef.ι).unionProd (Z₀.unionProd ∂Δ[1])).ι ≫ fst _ _ ≫ Ef.ι ≫ π ∧
      (∀ d (e : (Ef : SSet.{u}).obj d) (z : Z.obj d) (σ : (Δ[1] : SSet.{u}).obj d) hx,
        σ ∈ (stdSimplex.face {0}).obj d →
        a'.app d ⟨(e, z, σ), hx⟩ =
          a.app d ⟨(e.1, z), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr e.2))⟩) ∧
      ∀ d (e : (Ef : SSet.{u}).obj d) (z : Z.obj d) (σ : (Δ[1] : SSet.{u}).obj d) hx,
        σ ∈ (stdSimplex.face {1}).obj d ∨ z ∈ Z₀.obj d ∨ e.1 ∈ Eh.obj d →
        a'.app d ⟨(e, z, σ), hx⟩ = f₁.app d (e.1, z) := by
  let W := (Eh.preimage Ef.ι).unionProd (Z₀.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex))
  let k : (W : SSet.{u}) ⟶ E ⊗ Z := lift (W.ι ≫ fst _ _ ≫ Ef.ι) (W.ι ≫ snd _ _ ≫ fst _ _)
  have hk : Subcomplex.range k ≤ (Eh ⊔ Ef).unionProd Z₀ := by
    rintro d _ ⟨x, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr x.1.1.2))
  let A : (W : SSet.{u}).Subcomplex := (stdSimplex.face {0}).preimage (W.ι ≫ snd _ _ ≫ snd _ _)
  let B : (W : SSet.{u}).Subcomplex := (stdSimplex.face {1}).preimage (W.ι ≫ snd _ _ ≫ snd _ _) ⊔
    (Eh.unionProd Z₀).preimage k
  have hAB : ∀ d (x : (W : SSet.{u}).obj d), x ∈ A.obj d ∨ x ∈ B.obj d := fun d x ↦ by
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 x.2
    · obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h
      · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id Or.inl
      · exact Or.inr (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)))
    · exact Or.inr (Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)))
  obtain ⟨a', hA, hB⟩ := exists_piecewise A B hAB (A.ι ≫ Subcomplex.lift k hk ≫ a)
    (B.ι ≫ k ≫ f₁) (fun d x hxA hxB ↦ by
      obtain h | h := hxB
      · exact absurd hxA (notMem_face_zero_of_mem_face_one h)
      · exact (hf₁a d _ h _).symm)
  refine ⟨a', SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_,
    fun d e z σ hx hσ ↦ hA d ⟨(e, z, σ), hx⟩ hσ, fun d e z σ hx h ↦ hB d ⟨(e, z, σ), hx⟩
      (h.imp id fun h ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 h)⟩
  change q.app d (a'.app d x) = π.app d x.1.1.1
  obtain hx | hx := hAB d x
  · refine (congrArg (q.app d) (hA d x hx)).trans ?_
    exact congrArg (fun φ : ((Eh ⊔ Ef).unionProd Z₀ : SSet.{u}) ⟶ S ↦ φ.app d _) ha
  · refine (congrArg (q.app d) (hB d x hx)).trans ?_
    exact congrArg (fun φ : E ⊗ Z ⟶ S ↦ φ.app d _) hf₁

/-- **The induction step**: from `ζ₀` to a homotopy `ζ` out of it, constant over `S`, whose end `1`
and boundary lie in a part from which maps into `q` extend. -/
theorem prism (hq : leftFibrations q) {π : E ⟶ S} {Eh Ef : E.Subcomplex} {ζ : V ⊗ Δ[1] ⟶ E}
    {ζ₀ : V ⟶ Ef} {Vb : V.Subcomplex} (hζπ : ζ ≫ π = fst V Δ[1] ≫ ι₀ ≫ ζ ≫ π)
    (hζEh : Vb.unionProd (stdSimplex.face {1}) ≤ Eh.preimage ζ)
    (hζ₀ : ζ₀ ≫ Ef.ι = ι₀ ≫ ζ)
    (hext : ∀ (Z : SSet.{u}) (Z₀ : Z.Subcomplex) (a : (Eh.unionProd Z₀ : SSet.{u}) ⟶ Y),
      a ≫ q = (Eh.unionProd Z₀).ι ≫ fst E Z ≫ π →
      ∃ b : E ⊗ Z ⟶ Y, b ≫ q = fst E Z ≫ π ∧ (Eh.unionProd Z₀).ι ≫ b = a)
    (ih : MapsClassified q (Ef.ι ≫ π) (Eh.preimage Ef.ι) ζ₀ Vb) :
    MapsClassified q π (Eh ⊔ Ef) ζ (Vb.unionProd ∂Δ[1]) := by
  intro Z Z₀ a c ha hc hca
  have hle : Eh.unionProd Z₀ ≤ (Eh ⊔ Ef).unionProd Z₀ := fun d x hx ↦
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (((Subcomplex.mem_unionProd_iff _ _ _).1 hx).imp id Or.inl)
  obtain ⟨f₁, hf₁, hf₁ext⟩ := hext Z Z₀ (Subcomplex.homOfLE hle ≫ a)
    (by rw [Category.assoc, ha]; rfl)
  have hf₁a : ∀ d (x : (E ⊗ Z).obj d), x ∈ (Eh.unionProd Z₀).obj d →
      ∀ hx : x ∈ ((Eh ⊔ Ef).unionProd Z₀).obj d, f₁.app d x = a.app d ⟨x, hx⟩ := fun d x hx _ ↦
    congrArg (fun φ : (Eh.unionProd Z₀ : SSet.{u}) ⟶ Y ↦ φ.app d ⟨x, hx⟩) hf₁ext
  have hcf : ∀ d (w : ((V ⊗ Δ[1]) ⊗ Z).obj d),
      w.2 ∈ Z₀.obj d ∨ w.1.2 ∈ (stdSimplex.face {1}).obj d ∨ w.1.1 ∈ Vb.obj d →
      c.app d w = f₁.app d ((ζ ▷ Z).app d w) := fun d w hw ↦ by
    have hE : (ζ ▷ Z).app d w ∈ (Eh.unionProd Z₀).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (hw.imp id fun h ↦
        hζEh d ((Subcomplex.mem_unionProd_iff _ _ _).2 h))
    rw [hf₁a d _ hE (hle d hE)]
    exact hca d w ((Subcomplex.mem_unionProd_iff _ _ _).2 (hw.imp id fun h ↦
      (Subcomplex.mem_unionProd_iff _ _ _).2
        (h.imp (fun h₁ ↦ (mem_boundary_one_iff_mem_face _).2 (Or.inr h₁)) id))) (hle d hE)
  obtain ⟨L, hL, hLc, hLf⟩ := exists_homotopyAlong hq hζπ f₁ hf₁ c hc hcf
  obtain ⟨a', ha', ha'a, ha'f⟩ := exists_problemBoundary Z₀ a ha f₁ hf₁ hf₁a
  have e₀ : ∀ {d} (v : V.obj d), (ζ₀.app d v).1 = ζ.app d (v, stdSimplex.const 1 0 d) :=
    fun {d} v ↦ congrArg (fun φ : V ⟶ E ↦ φ.app d v) hζ₀
  obtain ⟨g, hg, hga, h₄, hh₄, hh₄₀, hh₄₁, hh₄r⟩ :=
    ih (Z ⊗ Δ[1]) (Z₀.unionProd ∂Δ[1]) a' ((α_ _ _ _).inv ≫ ι₀ ≫ L) ha'
      (SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine (congrArg (fun φ : ((V ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ S ↦ φ.app d _) hL).trans ?_
        exact congrArg (π.app d) (e₀ x.1).symm)
      (fun d ⟨v, z, σ⟩ hw hw' ↦ by
        change L.app d (((v, z), σ), stdSimplex.const 1 0 d) =
          a'.app d ⟨(ζ₀.app d v, z, σ), hw'⟩
        obtain h | h : σ ∈ (stdSimplex.face {0}).obj d ∨
            σ ∈ (stdSimplex.face {1}).obj d ∨ z ∈ Z₀.obj d ∨ v ∈ Vb.obj d := by
          obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hw
          · obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 h
            · exact ((mem_boundary_one_iff_mem_face _).1 h).imp id Or.inl
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · refine (hLc d v z σ _ h).trans (Eq.trans ?_ (ha'a d (ζ₀.app d v) z σ hw' h).symm)
          refine (hca d ((v, stdSimplex.const 1 0 d), z)
            ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
              ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
                ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d)))))))
            ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr ?_)))).trans ?_
          · change ζ.app d (v, stdSimplex.const 1 0 d) ∈ Ef.obj d
            rw [← e₀]
            exact (ζ₀.app d v).2
          · exact congrArg (a.app d) (Subtype.ext (Prod.ext (e₀ v).symm rfl))
        · refine (hLf d v z σ _ (h.imp id fun h ↦ h.imp id Or.inr)).trans
            (Eq.trans ?_ (ha'f d (ζ₀.app d v) z σ hw' (h.imp id fun h ↦ h.imp id fun hv ↦ ?_)).symm)
          · exact congrArg (fun e ↦ f₁.app d (e, z)) (e₀ v).symm
          · rw [e₀]
            exact hζEh d ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hv)))
  have hgf : ∀ d (e : (Ef : SSet.{u}).obj d) (z : Z.obj d) (σ : (Δ[1] : SSet.{u}).obj d),
      σ ∈ (stdSimplex.face {1}).obj d ∨ z ∈ Z₀.obj d ∨ e.1 ∈ Eh.obj d →
      g.app d (e, z, σ) = f₁.app d (e.1, z) := fun d e z σ h ↦ by
    have hx : ((e, z, σ) : ((Ef : SSet.{u}) ⊗ (Z ⊗ Δ[1])).obj d) ∈
        ((Eh.preimage Ef.ι).unionProd (Z₀.unionProd ∂Δ[1])).obj d := by
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      obtain h | h | h := h
      · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inr h))))
      · exact Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
      · exact Or.inr h
    refine (congrArg (fun φ : ((Eh.preimage Ef.ι).unionProd (Z₀.unionProd ∂Δ[1]) : SSet.{u}) ⟶ Y ↦
      φ.app d ⟨_, hx⟩) hga).trans ?_
    exact ha'f d e z σ hx h
  obtain ⟨Φ, hΦ, hΦ₁, hΦg, hΦf⟩ := exists_homotopyOut hq f₁ hf₁ g hg hgf
  obtain ⟨h, hh, hh₀, hh₁, hhr⟩ := exists_homotopy_of_pieces hq hζπ hζEh hζ₀ f₁ hf₁ c hcf L hL hLc
    hLf h₄ hh₄
    (fun d v z σ ρ h ↦ by
      obtain h | h := h
      · rw [eq_const_of_mem_face h]
        exact congrArg (fun φ : V ⊗ (Z ⊗ Δ[1]) ⟶ Y ↦ φ.app d (v, z, σ)) hh₄₀
      · exact congrArg (fun φ : ((Vb.unionProd (Z₀.unionProd ∂Δ[1]) : SSet.{u}) ⊗ Δ[1]) ⟶ Y ↦
          φ.app d (⟨(v, z, σ), (Subcomplex.mem_unionProd_iff _ _ _).2 (h.elim
            (fun h ↦ Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))) fun h ↦ h.imp
              (fun h ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)) id)⟩, ρ)) hh₄r)
    Φ hΦ hΦ₁ hΦf
    (fun d v z σ ↦ by
      refine (congrArg (fun φ : V ⊗ (Z ⊗ Δ[1]) ⟶ Y ↦ φ.app d (v, z, σ)) hh₄₁).trans ?_
      refine (hΦg d (ζ₀.app d v) z σ).symm.trans ?_
      exact congrArg (fun e ↦ Φ.app d ((e, z), σ)) (e₀ v))
  refine ⟨ι₀ ≫ Φ, by rw [Category.assoc, hΦ, ι₀_fst_assoc], ?_, h, hh, hh₀, hh₁, hhr⟩
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨e, z⟩, hx⟩ ↦ ?_
  change Φ.app d ((e, z), stdSimplex.const 1 0 d) = a.app d ⟨(e, z), hx⟩
  obtain hz | he | he := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
  · have h' := (Subcomplex.mem_unionProd_iff Eh Z₀ (e, z)).2 (Or.inl hz)
    exact (hΦf d (e, z) _ h').trans (hf₁a d _ h' hx)
  · have h' := (Subcomplex.mem_unionProd_iff Eh Z₀ (e, z)).2 (Or.inr he)
    exact (hΦf d (e, z) _ h').trans (hf₁a d _ h' hx)
  · refine (hΦg d ⟨e, he⟩ z _).trans ?_
    have hx' : ((⟨e, he⟩, z, stdSimplex.const 1 0 d) :
        ((Ef : SSet.{u}) ⊗ (Z ⊗ Δ[1])).obj d) ∈
        ((Eh.preimage Ef.ι).unionProd (Z₀.unionProd ∂Δ[1])).obj d :=
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl ((mem_boundary_one_iff_mem_face _).2 (Or.inl (const_mem_face.{u} 0 d))))))
    refine (congrArg (fun φ : ((Eh.preimage Ef.ι).unionProd (Z₀.unionProd ∂Δ[1]) : SSet.{u}) ⟶ Y ↦
      φ.app d ⟨_, hx'⟩) hga).trans ?_
    exact ha'a d _ z _ hx' (const_mem_face.{u} 0 d)

end MapsClassified

end SSet
