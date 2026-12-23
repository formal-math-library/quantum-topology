import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SquareCoherent

/-!
# Values on the vertices of the two faces of a square

A family of values at the points of a square gives each vertex of a face a factor: the value at
its point on the two faces of the square, each point of the diagonal read on the first face only,
and `1` elsewhere.  The product of the values over the points of one vertex of the surface is the
product of the factors of the vertices of faces in its class, at most two of them.  The values of
a function on the inner vertices after an exchange are those before it, read along the exchange.

## Main definition

* `GarsideBaxter.DonaldsonThomas.SideFlip.squareFactor`: the factor of a vertex of a face.

## Main statements

* `GarsideBaxter.DonaldsonThomas.SideFlip.prod_squareMap`: products over one vertex of the surface.
* `GarsideBaxter.DonaldsonThomas.SideFlip.prod_squareMap_of_glued`,
  `GarsideBaxter.DonaldsonThomas.SideFlip.prod_squareMap_of_inside`: its two shapes.
* `GarsideBaxter.DonaldsonThomas.SideFlip.sideValues_diagonalExchange`,
  `GarsideBaxter.DonaldsonThomas.SideFlip.faceValues_diagonalExchange`: the values after an
  exchange.
-/

open Cluster Cluster.FlipSeed FockGoncharov

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ} {F E : Type*}

namespace SideFlip

section Factor

variable (hm : 2 ≤ m) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) {K : Type*} [CommMonoid K]

open Classical in
/-- The value of `ψ` at the point of the square at the vertex `a` of a face, `1` if there is
none. -/
def squareFactor (ψ : QuadPoint m → K) (a : F × TriangleVertex m) : K :=
  ∏ i with quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1 = a, ψ i

variable {f₁ k₁ f₂ k₂} (ψ : QuadPoint m → K)

/-- The vertices off the square have no factor. -/
theorem squareFactor_of_ne {a : F × TriangleVertex m} (h₁ : a.1 ≠ f₁) (h₂ : a.1 ≠ f₂) :
    squareFactor hm f₁ k₁ f₂ k₂ ψ a = 1 := by
  classical
  refine Finset.prod_eq_one fun i hi => absurd (Finset.mem_filter.1 hi).2 ?_
  rcases exists_label (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm i with
    ⟨p, hp, -⟩ | ⟨p, hp, -⟩ <;> rw [hp]
  exacts [fun h => h₁ (congrArg Prod.fst h).symm, fun h => h₂ (congrArg Prod.fst h).symm]

/-- The factor on the first face. -/
theorem squareFactor_oldFirst (hf : f₁ ≠ f₂) (q : TriangleVertex m) :
    squareFactor hm f₁ k₁ f₂ k₂ ψ (oldFirst f₁ k₁ q) = ψ (firstLabel q) := by
  refine (Finset.prod_congr ?_ fun _ _ => rfl).trans (Finset.prod_singleton _ _)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => h ▸ quadVertex_firstPoint hm _ _ q⟩
  rcases exists_label (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm i with
    ⟨p, hp, hpi⟩ | ⟨p, hp, -⟩ <;> rw [hp] at h
  · exact Subtype.ext (by rw [← hpi, (rotate _).injective (congrArg Prod.snd h), firstLabel])
  · exact absurd (congrArg Prod.fst h).symm hf

/-- The factor on the second face, off the diagonal. -/
theorem squareFactor_oldSecond (hf : f₁ ≠ f₂) {q : TriangleVertex m} (hq : q.z ≠ 0) :
    squareFactor hm f₁ k₁ f₂ k₂ ψ (oldSecond f₂ k₂ q) = ψ (secondLabel q) := by
  refine (Finset.prod_congr ?_ fun _ _ => rfl).trans (Finset.prod_singleton _ _)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases exists_label (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm i with
      ⟨p, hp, -⟩ | ⟨p, hp, hpi⟩ <;> rw [hp] at h
    · exact absurd (congrArg Prod.fst h) hf
    · exact Subtype.ext (by rw [← hpi, (rotate _).injective (congrArg Prod.snd h), secondLabel])
  · subst h
    rcases exists_label (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm (secondLabel q) with
      ⟨p, -, hpi⟩ | ⟨p, hp, hpi⟩
    · have := congrArg Prod.snd hpi
      simp only [secondLabel, firstPoint, secondPoint] at this
      omega
    · rw [hp]
      have := p.valid
      have := q.valid
      simp only [secondLabel, secondPoint, Prod.mk.injEq] at hpi
      exact congrArg _ (by ext <;> omega)

variable {side : F → Fin 3 → E} [Fintype F]

open Classical in
/-- **The product over a vertex of the surface**, face by face. -/
theorem prod_squareMap (v : Quot (VertexGlued side m)) :
    ∏ i with squareMap side f₁ k₁ f₂ k₂ hm i = v, ψ i =
      ∏ a with Quot.mk (VertexGlued side m) a = v, squareFactor hm f₁ k₁ f₂ k₂ ψ a := by
  refine (Finset.prod_fiberwise_of_maps_to
    (g := fun i : QuadPoint m => quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1)
    (t := {a | Quot.mk (VertexGlued side m) a = v})
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩) ψ).symm.trans ?_
  · exact (Finset.mem_filter.1 hi).2
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact ⟨And.right, fun h => ⟨(congrArg (Quot.mk _) h).trans ha, h⟩⟩

open Classical in
/-- A vertex on no side is alone. -/
theorem prod_squareMap_of_inside (hle : Surface.SideLeTwo side) {a : F × TriangleVertex m}
    (ha : ∀ k, faceWeight a.2 k ≠ 0) :
    ∏ i with squareMap side f₁ k₁ f₂ k₂ hm i = Quot.mk _ a, ψ i =
      squareFactor hm f₁ k₁ f₂ k₂ ψ a := by
  rw [prod_squareMap]
  refine (Finset.prod_congr ?_ fun _ _ => rfl).trans (Finset.prod_singleton _ _)
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases eq_or_glued_of_mk_eq hle h with rfl | ⟨k, l, -, -, -, hl, -⟩
  exacts [rfl, absurd hl (ha _)]

open Classical in
/-- **A vertex on a glued side** has the factors of its two readings. -/
theorem prod_squareMap_of_glued (hle : Surface.SideLeTwo side) {f g : F} {k l : Fin 3}
    (hne : (f, k) ≠ (g, l)) (hs : side f k = side g l) {p r : TriangleVertex m}
    (hp : faceWeight p (k + 2) = 0) (hr : faceWeight r (l + 2) = 0)
    (h : faceWeight r l = faceWeight p (k + 1)) :
    ∏ i with squareMap side f₁ k₁ f₂ k₂ hm i = Quot.mk _ (f, p), ψ i =
      squareFactor hm f₁ k₁ f₂ k₂ ψ (f, p) * squareFactor hm f₁ k₁ f₂ k₂ ψ (g, r) := by
  have h' : faceWeight p k = faceWeight r (l + 1) := by
    have := sum_faceWeight p k
    have := sum_faceWeight r l
    omega
  have hab : ((f, p) : F × TriangleVertex m) ≠ (g, r) := fun e => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact hne (Prod.ext rfl (add_right_cancel (eq_of_faceWeight_eq_zero hp hr)))
  rw [prod_squareMap, ← Finset.prod_pair hab]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext ⟨f', p'⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun e => ?_, ?_⟩
  · rcases eq_or_glued_of_mk_eq hle e.symm with e | ⟨k', l', hne', hs', hp', hr', e₁, e₂⟩
    · exact Or.inl e.symm
    obtain rfl : k = k' := add_right_cancel (eq_of_faceWeight_eq_zero hp hp')
    simp only at hne' hs' e₁ e₂ hr'
    rcases hle (g, l) (f, k) (f', l') hs.symm hs' with e | e | e
    · exact absurd e.symm hne
    · exact absurd e hne'
    · rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact Or.inr (Prod.ext rfl (eq_of_mem_side hr' hr (by dsimp only at *; omega)))
  · rintro (e | e) <;> rw [e]
    exact (Quot.sound ⟨k, l, hne, hs, hp, hr, h, h'.symm⟩).symm

end Factor

section Values

variable [DecidableEq F] {S : Type*} [TopologicalSpace S] {T : Surface.IdealTriangulation S F E}
  {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂) (hd : T.side f₁ k₁ = T.side f₂ k₂) {K : Type*}

variable (y : InnerVertex T.side m → K)

open Surface.DiagonalExchange in
/-- **The values on a glued side after the exchange**, other than the diagonal. -/
theorem sideValues_diagonalExchange [One K] {q q' : F × Fin 3} (h₁ : q ≠ (f₁, k₁))
    (h₂ : q ≠ (f₂, k₂)) (hq : (T.diagonalExchange hf hd).IsMate q q') {t : ℕ} (ht : 0 < t)
    (htm : t < m) :
    sideValues (T.diagonalExchange hf hd) (y ∘ innerVertexEquiv hf hd T.side_le_two) q t =
      sideValues T y (perm f₁ k₁ f₂ k₂ q) t := by
  set v := innerSideVertex (T.diagonalExchange hf hd) q ⟨q', hq⟩ ht htm
  obtain ⟨p, hv, hp⟩ : ∃ p, v.1 = Quot.mk _ (q.1, p) ∧ faceWeight p = sideWeight m q.2 t :=
    ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
  obtain ⟨e, hp₂, hpk⟩ := (isSideMap_toOld hf hd T.side_le_two).map_side q h₁ h₂ p
    (by rw [hp, sideWeight_add_two])
  rw [hp, sideWeight_self] at hpk
  have h := sideValues_eq (x := y) (v := innerVertexEquiv hf hd T.side_le_two v)
    (f := (perm f₁ k₁ f₂ k₂ q).1) (p := (toOld f₁ k₁ f₂ k₂ (q.1, p)).2)
    ((congrArg (vertexEquiv hf hd T.side_le_two) hv).trans
      (congrArg (Quot.mk _) (Prod.ext e rfl))) hp₂
  rw [hpk] at h
  exact (dif_pos ⟨ht, htm, q', hq⟩).trans h.symm

/-- **The values inside a face off the exchanged square.** -/
theorem faceValues_diagonalExchange {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (w : TripleIndex m) :
    faceValues (T.diagonalExchange hf hd) (y ∘ innerVertexEquiv hf hd T.side_le_two) f w =
      faceValues T y f w := by
  set v := innerFaceVertex (T.diagonalExchange hf hd) f w
  obtain ⟨p, hv, hp⟩ : ∃ p, v.1 = Quot.mk _ (f, p) ∧ faceWeight p = w.1 :=
    ⟨_, rfl, faceWeight_weightVertex _ _ _⟩
  refine (faceValues_eq (x := y) (v := innerVertexEquiv hf hd T.side_le_two v) ?_ hp).symm
  exact (congrArg (vertexEquiv hf hd T.side_le_two) hv).trans
    (congrArg (Quot.mk _) (toOld_of_ne h₁ h₂ p))

end Values

end SideFlip

end GarsideBaxter.DonaldsonThomas
