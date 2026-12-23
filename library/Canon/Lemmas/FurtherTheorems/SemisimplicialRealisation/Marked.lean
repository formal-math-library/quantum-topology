/-
Points of the realisation of a semisimplicial space with chosen vertices.
-/
import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Degeneracies
import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Parts
import Canon.Lemmas.FurtherTheorems.SemisimplicialRealisation.Points

/-!
# Points with marks

A mark on a point of the realisation of a semisimplicial space is a number inside the part of the
unit interval that belongs to one of its vertices.  So a point with `n + 1` marks has a simplex with
`n + 1` vertices, and the points with marks form a space homotopy equivalent to that of the
simplices.

## Main definitions

* `FurtherTheorems.SemisimplicialRealisation.IsMark p c`: the number `c` is a mark on the point `p`.
* `FurtherTheorems.SemisimplicialRealisation.Marked A n`: the space of the points with `n + 1` marks.

## Main results

* `FurtherTheorems.SemisimplicialRealisation.exists_continuousMap`: continuous maps on marked points.
-/

open CategoryTheory Limits Opposite SemiSimplexCategory

noncomputable section

namespace FurtherTheorems.SemisimplicialRealisation

variable {A : SemiSimplicialObject TopCat.{0}}

/-- The number `c` lies inside the part of a vertex of the point `p`. -/
def IsMark (p : realisation A) (c : ℝ) : Prop :=
  ∃ (r : SemiSimplexCategory) (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (r.len + 1)))
    (j : Fin (r.len + 1)), point a u = p ∧ InPart u c j

/-- The marks on the class of a point of a simplex. -/
theorem isMark_point_iff {r : SemiSimplexCategory} {a : A.obj (op r)}
    {u : stdSimplex ℝ (Fin (r.len + 1))} {c : ℝ} :
    IsMark (point a u) c ↔ ∃ j, InPart u c j := by
  refine ⟨fun ⟨q, b, v, j, h, hj⟩ ↦ ?_, fun ⟨j, h⟩ ↦ ⟨r, a, u, j, rfl, h⟩⟩
  have := eq_of_point_eq (fun r _ u ↦ ∃ j : Fin (r.len + 1), InPart u c j)
    (fun {q r} ε a u ↦ propext ⟨fun ⟨j, h⟩ ↦ ⟨_, h.map (homEquiv ε).monotone⟩, fun ⟨k, h⟩ ↦ ?_⟩) h
  · exact this.mp ⟨j, hj⟩
  · obtain ⟨j, -, h⟩ := h.exists_of_map (homEquiv ε).strictMono
    exact ⟨j, h⟩

/-- The points with a given mark form an open set. -/
theorem isOpen_isMark (c : ℝ) : IsOpen {p : realisation A | IsMark p c} := by
  refine isOpen_iff.2 fun r ↦ ?_
  simp only [Set.mem_ofPred_eq, isMark_point_iff, Set.ofPred_exists]
  exact isOpen_iUnion fun j ↦ (isOpen_inPart j).preimage (continuous_snd.prodMk continuous_const)

/-- Every point has a mark. -/
theorem exists_isMark (p : realisation A) : ∃ c, IsMark p c := by
  obtain ⟨r, a, u, rfl⟩ := exists_point_eq p
  obtain ⟨c, h⟩ := exists_inPart u
  exact ⟨c, isMark_point_iff.2 h⟩

variable (A) in
/-- The points with `n + 1` marks in order. -/
abbrev Marked (n : SimplexCategory) : Type :=
  {p : realisation A × (Fin (n.len + 1) → ℝ) // Monotone p.2 ∧ ∀ i, IsMark p.1 (p.2 i)}

variable {m n : SimplexCategory} {q r : SemiSimplexCategory}

/-- Some of the marks of a marked point. -/
def pullMarks (α : m ⟶ n) : C(Marked A n, Marked A m) where
  toFun p := ⟨(p.1.1, p.1.2 ∘ α.toOrderHom), p.2.1.comp α.toOrderHom.monotone, fun _ ↦ p.2.2 _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.fst.prodMk (continuous_pi fun i ↦ ?_)) _
    exact (continuous_apply _).comp continuous_subtype_val.snd

/-- The marks `s i` lie in the parts of the vertices `φ i`. -/
def InParts (u : stdSimplex ℝ (Fin (r.len + 1))) (s : Fin (n.len + 1) → ℝ)
    (φ : n ⟶ toSimplexCategory.obj r) : Prop :=
  ∀ i, InPart u (s i) (φ.toOrderHom i)

/-- Marks in order lie in the parts of vertices in order. -/
theorem exists_inParts {u : stdSimplex ℝ (Fin (r.len + 1))} {s : Fin (n.len + 1) → ℝ}
    (hs : Monotone s) (h : ∀ i, ∃ j, InPart u (s i) j) :
    ∃ φ : n ⟶ toSimplexCategory.obj r, InParts u s φ := by
  choose φ hφ using h
  exact ⟨SimplexCategory.Hom.mk ⟨φ, fun i j hij ↦ (hφ i).le (hφ j) (hs hij)⟩, hφ⟩

/-- A marked point is the class of a point of a simplex with marks in the parts of vertices. -/
theorem exists_point_inParts (p : Marked A n) :
    ∃ (r : SemiSimplexCategory) (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r))
      (u : stdSimplex ℝ (Fin (r.len + 1))), point a u = p.1.1 ∧ InParts u p.1.2 φ := by
  obtain ⟨r, a, u, h⟩ := exists_point_eq p.1.1
  obtain ⟨φ, hφ⟩ := exists_inParts p.2.1 fun i ↦ isMark_point_iff.1 (h ▸ p.2.2 i)
  exact ⟨r, φ, a, u, h, hφ⟩

/-- The vertices in whose parts the marks lie are unique. -/
theorem InParts.unique {u : stdSimplex ℝ (Fin (r.len + 1))} {s : Fin (n.len + 1) → ℝ}
    {φ ψ : n ⟶ toSimplexCategory.obj r} (h : InParts u s φ) (h' : InParts u s ψ) : φ = ψ :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ (h i).unique (h' i)))

/-- The marks on a point of a face lie in the parts of the vertices of the face. -/
theorem InParts.exists_of_map {u : stdSimplex ℝ (Fin (q.len + 1))} {s : Fin (n.len + 1) → ℝ}
    {ε : q ⟶ r} {φ : n ⟶ toSimplexCategory.obj r}
    (h : InParts (stdSimplex.map (homEquiv ε) u) s φ) :
    ∃ ψ : n ⟶ toSimplexCategory.obj q, ψ ≫ toSimplexCategory.map ε = φ ∧ InParts u s ψ := by
  choose ψ hψ hψ' using fun i ↦ (h i).exists_of_map (homEquiv ε).strictMono
  refine ⟨SimplexCategory.Hom.mk ⟨ψ, fun i j hij ↦ (homEquiv ε).le_iff_le.1 ?_⟩, ?_, hψ'⟩
  · exact ((hψ i).trans_le (φ.toOrderHom.monotone hij)).trans_eq (hψ j).symm
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hψ))

/-- The marks on a point are marks on its image in the parts of the images of the vertices. -/
theorem InParts.map {u : stdSimplex ℝ (Fin (q.len + 1))} {s : Fin (n.len + 1) → ℝ}
    {φ : n ⟶ toSimplexCategory.obj q} (h : InParts u s φ) (ε : q ⟶ r) :
    InParts (stdSimplex.map (homEquiv ε) u) s (φ ≫ toSimplexCategory.map ε) :=
  fun i ↦ (h i).map (homEquiv ε).monotone

/-- The points of a space of simplices with marks in the parts of given vertices form an open
set. -/
theorem isOpen_inParts (φ : n ⟶ toSimplexCategory.obj r) :
    IsOpen {p : stdSimplex ℝ (Fin (r.len + 1)) × (Fin (n.len + 1) → ℝ) | InParts p.1 p.2 φ} := by
  simp only [InParts, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i ↦ (isOpen_inPart (r := r.len) (φ.toOrderHom i)).preimage
    (f := fun p : stdSimplex ℝ (Fin (r.len + 1)) × (Fin (n.len + 1) → ℝ) ↦ (p.1, p.2 i))
      (by fun_prop)

section

variable {T Y : Type}
  (F : ∀ {r : SemiSimplexCategory} (_ : n ⟶ toSimplexCategory.obj r),
    A.obj (op r) → stdSimplex ℝ (Fin (r.len + 1)) → T → Y)
  (hε : ∀ {q r : SemiSimplexCategory} (ε : q ⟶ r) (φ : n ⟶ toSimplexCategory.obj q)
    (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (q.len + 1))) (t : T), F φ (A.map ε.op a) u t =
      F (φ ≫ toSimplexCategory.map ε) a (stdSimplex.map (homEquiv ε) u) t)

include hε

/-- A function of the simplices with chosen vertices that agrees on faces is a function of the
points with marks. -/
theorem exists_inParts_of_point_eq {a : A.obj (op q)} {u : stdSimplex ℝ (Fin (q.len + 1))}
    {b : A.obj (op r)} {v : stdSimplex ℝ (Fin (r.len + 1))} (h : point a u = point b v)
    {s : Fin (n.len + 1) → ℝ} {φ : n ⟶ toSimplexCategory.obj q} (hφ : InParts u s φ) (t : T) :
    ∃ ψ : n ⟶ toSimplexCategory.obj r, InParts v s ψ ∧ F ψ b v t = F φ a u t := by
  have := eq_of_point_eq (fun r a u ↦ {y | ∃ φ : n ⟶ toSimplexCategory.obj r,
    InParts u s φ ∧ F φ a u t = y}) (fun {q r} ε a u ↦ Set.ext fun y ↦ ⟨?_, ?_⟩) h
  · exact this.subset ⟨φ, hφ, rfl⟩
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨_, hφ.map ε, (hε ε φ a u t).symm⟩
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨ψ, rfl, hψ⟩ := hφ.exists_of_map
    exact ⟨ψ, hψ, hε ε ψ a u t⟩

/-- **Continuous maps on marked points** are given by continuous functions of the simplices with
chosen vertices. -/
theorem exists_continuousMap [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace Y]
    (hF : ∀ {r : SemiSimplexCategory} (φ : n ⟶ toSimplexCategory.obj r), Continuous
      fun p : (A.obj (op r) × stdSimplex ℝ (Fin (r.len + 1))) × T ↦ F φ p.1.1 p.1.2 p.2) :
    ∃ G : C(Marked A n × T, Y), ∀ {r : SemiSimplexCategory} (φ : n ⟶ toSimplexCategory.obj r)
      (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (r.len + 1))) (p : Marked A n) (t : T),
      point a u = p.1.1 → InParts u p.1.2 φ → G (p, t) = F φ a u t := by
  have key (p : Marked A n × T) : ∃ y, ∀ {r : SemiSimplexCategory}
      (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r)) (u : stdSimplex ℝ (Fin (r.len + 1))),
      point a u = p.1.1.1 → InParts u p.1.1.2 φ → y = F φ a u p.2 := by
    obtain ⟨r, φ, a, u, h, hφ⟩ := exists_point_inParts p.1
    refine ⟨F φ a u p.2, fun ψ b v h' hψ ↦ ?_⟩
    obtain ⟨ψ', hψ', e⟩ := exists_inParts_of_point_eq F hε (h.trans h'.symm) hφ p.2
    rw [← e, hψ'.unique hψ]
  choose G hG using key
  refine ⟨⟨G, continuous_def.2 fun O hO ↦ ?_⟩, fun φ a u p t ↦ hG (p, t) φ a u⟩
  let N : Set (realisation A × (Fin (n.len + 1) → ℝ) × T) :=
    {x | ∃ (r : SemiSimplexCategory) (φ : n ⟶ toSimplexCategory.obj r) (a : A.obj (op r))
      (u : stdSimplex ℝ (Fin (r.len + 1))), point a u = x.1 ∧ InParts u x.2.1 φ ∧ F φ a u x.2.2 ∈ O}
  have hN : IsOpen N := by
    refine isOpen_prod_iff.2 fun r ↦ ?_
    have : {p : (A.obj (op r) × stdSimplex ℝ (Fin (r.len + 1))) × (Fin (n.len + 1) → ℝ) × T |
        (point p.1.1 p.1.2, p.2) ∈ N} = ⋃ φ : n ⟶ toSimplexCategory.obj r,
          {p | InParts p.1.2 p.2.1 φ ∧ F φ p.1.1 p.1.2 p.2.2 ∈ O} := by
      ext p
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨q, φ, a, u, h, hφ, hO⟩
        obtain ⟨ψ, hψ, e⟩ := exists_inParts_of_point_eq F hε h hφ p.2.2
        exact ⟨ψ, hψ, e ▸ hO⟩
      · rintro ⟨φ, hφ, hO⟩
        exact ⟨r, φ, _, _, rfl, hφ, hO⟩
    rw [this]
    refine isOpen_iUnion fun φ ↦ IsOpen.inter ?_ ?_
    · exact (isOpen_inParts φ).preimage (continuous_fst.snd.prodMk continuous_snd.fst)
    · exact hO.preimage ((hF φ).comp (continuous_fst.prodMk continuous_snd.snd))
  have : G ⁻¹' O = (fun p : Marked A n × T ↦ (p.1.1.1, p.1.1.2, p.2)) ⁻¹' N := by
    ext p
    constructor
    · intro h
      obtain ⟨r, φ, a, u, hp, hφ⟩ := exists_point_inParts p.1
      exact ⟨r, φ, a, u, hp, hφ, hG p φ a u hp hφ ▸ h⟩
    · rintro ⟨r, φ, a, u, h, hφ, hO⟩
      exact Set.mem_preimage.2 ((hG p φ a u h hφ).symm ▸ hO)
  rw [this]
  exact hN.preimage (by fun_prop)

end

end FurtherTheorems.SemisimplicialRealisation
