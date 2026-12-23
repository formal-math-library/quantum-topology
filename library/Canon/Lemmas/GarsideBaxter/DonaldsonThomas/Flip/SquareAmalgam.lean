import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.GluedRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.QuadBasic
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideFlip

/-!
# A square in a triangulated surface

The vertices of a square of two faces glued along a diagonal go to the vertices of the surface;
the vertices inside the square stay alone and inner. The exchange matrix is the amalgamation of
the matrix of the square and a rest, the arrows of the other faces, that does not see them, and
so is the matrix after the exchange of the diagonal.

* `GarsideBaxter.DonaldsonThomas.SideFlip.squareMap`: the vertices of the square in the surface.
* `GarsideBaxter.DonaldsonThomas.SideFlip.isAmalgam_square`: the matrix before the exchange.
* `GarsideBaxter.DonaldsonThomas.SideFlip.vertexExchange_flipSide`: the matrix after it.
-/

open Cluster Cluster.FlipSeed

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ}

/-- A map commutes with the lower new triangle. -/
theorem map_lower {I J : Type*} (φ : I → J) (T₁ T₂ : TriangleVertex m → I) (q : TriangleVertex m) :
    φ (Flip.lower T₁ T₂ q) = Flip.lower (φ ∘ T₁) (φ ∘ T₂) q := by
  unfold Flip.lower
  split_ifs <;> rfl

/-- A map commutes with the upper new triangle. -/
theorem map_upper {I J : Type*} (φ : I → J) (T₁ T₂ : TriangleVertex m → I) (q : TriangleVertex m) :
    φ (Flip.upper T₁ T₂ q) = Flip.upper (φ ∘ T₁) (φ ∘ T₂) q := by
  unfold Flip.upper
  split_ifs <;> rfl

section Amalgamate

variable {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C]

/-- Amalgamating twice is amalgamating along the composite. -/
theorem amalgamate_amalgamate (g : B → C) (e : A → B) (M : Matrix A A ℤ) :
    amalgamate g (amalgamate e M) = amalgamate (g ∘ e) M := by
  ext a b
  simp only [amalgamate, Matrix.of_apply, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := {i | g i = a})
    (s := {i | g (e i) = a}) (fun i hi => by simpa using hi)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext x; simp_all) fun x _ => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := e) (t := {j | g j = b})
    (s := {j | g (e j) = b}) (fun j hj => by simpa using hj)]
  exact Finset.sum_congr rfl fun j hj => Finset.sum_congr (by ext y; simp_all) fun _ _ => rfl

omit [DecidableEq B] in
/-- Amalgamation is additive. -/
theorem amalgamate_add (g : B → C) (M M' : Matrix B B ℤ) :
    amalgamate g (M + M') = amalgamate g M + amalgamate g M' := by
  ext a b
  simp [amalgamate, Finset.sum_add_distrib]

/-- Amalgamating along an image of a bijection. -/
theorem amalgamate_comp_equiv {A' : Type*} [Fintype A'] (g : A → C) (e : A' ≃ A)
    (M : Matrix A A ℤ) (M' : Matrix A' A' ℤ) (h : ∀ p r, M (e p) (e r) = M' p r) :
    amalgamate (g ∘ e) M' = amalgamate g M := by
  ext a b
  simp only [amalgamate, Matrix.of_apply, Function.comp_apply, Finset.sum_filter]
  refine Fintype.sum_equiv e _ _ fun p => if_congr Iff.rfl ?_ rfl
  exact Fintype.sum_equiv e _ _ fun r => if_congr Iff.rfl (h p r).symm rfl

end Amalgamate

namespace SideFlip

variable {F E : Type*} {side : F → Fin 3 → E} {f₁ : F} {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3}

variable (side f₁ k₁ f₂ k₂) in
/-- The vertex of the surface at a point of the square. -/
noncomputable def squareMap (hm : 2 ≤ m) (p : QuadPoint m) : Quot (VertexGlued side m) :=
  Quot.mk _ (quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) p.1)

variable (hm : 2 ≤ m)

/-- The square map on the first old face. -/
theorem squareMap_firstLabel (q : TriangleVertex m) :
    squareMap side f₁ k₁ f₂ k₂ hm (firstLabel q) = Quot.mk _ (oldFirst f₁ k₁ q) :=
  congrArg _ (quadVertex_firstPoint hm _ _ q)

/-- A point of the square is a vertex of one of the two faces. -/
theorem exists_label (i : QuadPoint m) :
    (∃ q, quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1 = oldFirst f₁ k₁ q ∧
        firstPoint q = i.1) ∨
      ∃ q, quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1 = oldSecond f₂ k₂ q ∧
        secondPoint q = i.1 := by
  by_cases h : i.1.2 ≤ 0
  · obtain ⟨q, hq⟩ := exists_firstPoint i.2 h
    exact Or.inl ⟨q, by rw [← hq, quadVertex_firstPoint], hq⟩
  · obtain ⟨q, hq⟩ := exists_secondPoint i.2 (not_le.1 h).le
    refine Or.inr ⟨q, ?_, hq⟩
    have := q.valid
    rw [quadVertex, dif_pos i.2, dif_neg h]
    refine congrArg _ ?_
    have h₁ := congrArg Prod.fst hq
    have h₂ := congrArg Prod.snd hq
    simp only [secondPoint] at h₁ h₂
    ext <;> dsimp only <;> omega

variable (hd : side f₁ k₁ = side f₂ k₂) (hf : f₁ ≠ f₂)
include hd hf

/-- The two readings of a vertex of the diagonal. -/
theorem vertexGlued_diag {p r : TriangleVertex m} (hp : p.z = 0) (hx : r.x = p.y) (hy : r.y = p.x) :
    VertexGlued side m (oldFirst f₁ k₁ p) (oldSecond f₂ k₂ r) := by
  refine ⟨k₁, k₂, fun e => hf (congrArg Prod.fst e), hd, ?_⟩
  obtain ⟨a1, a2, -, -⟩ := fin_three_shift k₁
  obtain ⟨b1, b2, -, -⟩ := fin_three_shift k₂
  have := p.valid
  have := r.valid
  have e₁ := faceWeight_rotate_one (k₁ + 1) p
  have e₂ := faceWeight_rotate_two (k₁ + 1) p
  have e₃ := faceWeight_rotate_one (k₂ + 1) r
  have e₄ := faceWeight_rotate_two (k₂ + 1) r
  simp only [oldFirst, oldSecond, a1, a2, b1, b2, faceWeight_rotate_self] at e₁ e₂ e₃ e₄ ⊢
  omega

/-- The square map on the second old face. -/
theorem squareMap_secondLabel (q : TriangleVertex m) :
    squareMap side f₁ k₁ f₂ k₂ hm (secondLabel q) = Quot.mk _ (oldSecond f₂ k₂ q) := by
  rcases exists_label (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm (secondLabel q) with
    ⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩ <;> rw [squareMap, hp]
  · have := p.valid
    have := q.valid
    simp only [secondLabel, firstPoint, secondPoint, Prod.mk.injEq] at hpq
    exact Quot.sound (vertexGlued_diag hd hf (by omega) (by omega) (by omega))
  · have := p.valid
    have := q.valid
    simp only [secondLabel, secondPoint, Prod.mk.injEq] at hpq
    rw [show p = q by ext <;> omega]

variable (hle : Surface.SideLeTwo side)
include hle

/-- The vertices of faces at a point inside the square are those of the two faces at it. -/
theorem rep_of_isInner {u i : QuadPoint m} (hu : IsInner (m : ℤ) u.1) (hi : i = u)
    {a : F × TriangleVertex m} (ha : Quot.mk _ a = squareMap side f₁ k₁ f₂ k₂ hm i) :
    ((∃ q, a = oldFirst f₁ k₁ q ∧ firstPoint q = u.1) ∨
        ∃ q, a = oldSecond f₂ k₂ q ∧ secondPoint q = u.1) ∧
      ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 → (a.1, k) = (f₁, k₁) ∨ (a.1, k) = (f₂, k₂) := by
  subst hi
  let S : F × TriangleVertex m → Prop := fun a =>
    (∃ q, a = oldFirst f₁ k₁ q ∧ firstPoint q = i.1) ∨
      ∃ q, a = oldSecond f₂ k₂ q ∧ secondPoint q = i.1
  obtain ⟨a1, a2, -, -⟩ := fin_three_shift k₁
  obtain ⟨b1, b2, -, -⟩ := fin_three_shift k₂
  have hside : ∀ a, S a → ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 →
      (a.1, k) = (f₁, k₁) ∨ (a.1, k) = (f₂, k₂) := by
    rintro a (⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩) k hk <;>
      simp only [IsInner, ← hq, firstPoint, secondPoint] at hu
    · have := q.valid
      have e := faceWeight_rotate_two (k₁ + 1) q
      rcases Surface.fin_three_cases k₁ k with rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [oldFirst, e] at hk
        omega
      · simp only [oldFirst, show k₁ + 2 + 2 = k₁ + 1 from (fin_three_shift k₁).2.2.2,
          faceWeight_rotate_self] at hk
        omega
    · have := q.valid
      have e := faceWeight_rotate_two (k₂ + 1) q
      rcases Surface.fin_three_cases k₂ k with rfl | rfl | rfl
      · exact Or.inr rfl
      · rw [oldSecond, e] at hk
        omega
      · simp only [oldSecond, show k₂ + 2 + 2 = k₂ + 1 from (fin_three_shift k₂).2.2.2,
          faceWeight_rotate_self] at hk
        omega
  have hglue : ∀ a b, VertexGlued side m a b → S a → S b := by
    rintro ⟨g, x⟩ ⟨g', y⟩ ⟨k, l, hne, hs, hx, hy, e₁, e₂⟩ hS
    have other : ∀ d d' : F × Fin 3, d ≠ d' → side d.1 d.2 = side d'.1 d'.2 → (g, k) = d →
        (g', l) = d' := by
      rintro ⟨df, dk⟩ d' hdd hd' e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      rcases hle (g', l) (g, k) d' hs.symm hd' with h | h | h
      exacts [absurd h.symm hne, absurd h hdd, h]
    rcases hside _ hS k hx with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (other (g, k) (f₂, k₂)
        (fun e => hf (congrArg Prod.fst e)) hd rfl)
      rcases hS with ⟨q, hq, hqu⟩ | ⟨q, hq, -⟩
      swap
      · exact absurd (congrArg Prod.fst hq) hf
      obtain ⟨r, rfl⟩ := (rotate (l + 1)).surjective y
      refine Or.inr ⟨r, rfl, ?_⟩
      have := q.valid
      have := r.valid
      have e₃ := faceWeight_rotate_one (k + 1) q
      have e₄ := faceWeight_rotate_two (k + 1) q
      have e₅ := faceWeight_rotate_one (l + 1) r
      have e₆ := faceWeight_rotate_two (l + 1) r
      simp only [oldFirst, Prod.mk.injEq, true_and] at hq
      simp only [hq, a1, a2, b1, b2, faceWeight_rotate_self] at e₁ e₂ e₃ e₄ e₅ e₆ hx hy
      rw [← hqu]
      simp only [firstPoint, secondPoint, Prod.mk.injEq]
      omega
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (other (g, k) (f₁, k₁)
        (fun e => hf (congrArg Prod.fst e).symm) hd.symm rfl)
      rcases hS with ⟨q, hq, -⟩ | ⟨q, hq, hqu⟩
      · exact absurd (congrArg Prod.fst hq).symm hf
      obtain ⟨r, rfl⟩ := (rotate (l + 1)).surjective y
      refine Or.inl ⟨r, rfl, ?_⟩
      have := q.valid
      have := r.valid
      have e₃ := faceWeight_rotate_one (k + 1) q
      have e₄ := faceWeight_rotate_two (k + 1) q
      have e₅ := faceWeight_rotate_one (l + 1) r
      have e₆ := faceWeight_rotate_two (l + 1) r
      simp only [oldSecond, Prod.mk.injEq, true_and] at hq
      simp only [hq, a1, a2, b1, b2, faceWeight_rotate_self] at e₁ e₂ e₃ e₄ e₅ e₆ hx hy
      rw [← hqu]
      simp only [firstPoint, secondPoint, Prod.mk.injEq]
      omega
  have hsymm : ∀ a b, VertexGlued side m a b → VertexGlued side m b a :=
    fun a b ⟨k, l, h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨l, k, h₁.symm, h₂.symm, h₄, h₃, h₆.symm, h₅.symm⟩
  have hSi : S (quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1) := exists_label hm i
  have hSa : S a := by
    have key := congrArg (Quot.lift S fun a b h =>
      propext ⟨hglue a b h, hglue b a (hsymm a b h)⟩) ha
    exact key.mpr hSi
  exact ⟨hSa, hside a hSa⟩

/-- A vertex inside the square is alone. -/
theorem eq_of_squareMap_eq {u i : QuadPoint m} (hu : IsInner (m : ℤ) u.1)
    (h : squareMap side f₁ k₁ f₂ k₂ hm i = squareMap side f₁ k₁ f₂ k₂ hm u) : i = u := by
  refine Subtype.ext ?_
  have hS := (rep_of_isInner hm hd hf hle hu rfl
    (a := quadVertex hm (oldFirst f₁ k₁) (oldSecond f₂ k₂) i.1) h).1
  rcases exists_label (f₁ := f₁) (k₁ := k₁) (f₂ := f₂) (k₂ := k₂) hm i with
    ⟨p, hp, hpi⟩ | ⟨p, hp, hpi⟩ <;> rcases hS with ⟨q, hq, hqu⟩ | ⟨q, hq, hqu⟩ <;>
    rw [hp] at hq
  · rw [← hpi, ← hqu, (rotate _).injective (congrArg Prod.snd hq)]
  · exact absurd (congrArg Prod.fst hq) hf
  · exact absurd (congrArg Prod.fst hq).symm hf
  · rw [← hpi, ← hqu, (rotate _).injective (congrArg Prod.snd hq)]

/-- A vertex inside the square is an inner vertex of the surface. -/
theorem isInner_squareMap {u : QuadPoint m} (hu : IsInner (m : ℤ) u.1) :
    ∀ a, Quot.mk _ a = squareMap side f₁ k₁ f₂ k₂ hm u → ∀ k : Fin 3,
      faceWeight a.2 (k + 2) = 0 → ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side q.1 q.2 = side a.1 k := by
  rintro ⟨f, p⟩ ha k hk
  rcases (rep_of_isInner hm hd hf hle hu rfl ha).2 k hk with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨(f₂, k₂), fun e => hf (congrArg Prod.fst e).symm, hd.symm⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨(f₁, k₁), fun e => hf (congrArg Prod.fst e), hd⟩

variable [DecidableEq F]

/-- The image of a vertex of the new first face. -/
theorem vertexEquiv_lower (q : TriangleVertex m) :
    vertexEquiv hf hd hle (Quot.mk _ (f₁, rotate k₁ q)) =
      squareMap side f₁ k₁ f₂ k₂ hm (Flip.lower firstLabel secondLabel q) := by
  rw [vertexEquiv_mk, toOld_fst, map_lower (Quot.mk (VertexGlued side m)),
    map_lower (squareMap side f₁ k₁ f₂ k₂ hm),
    show squareMap side f₁ k₁ f₂ k₂ hm ∘ firstLabel = Quot.mk _ ∘ oldFirst f₁ k₁ from
      funext (squareMap_firstLabel hm),
    show squareMap side f₁ k₁ f₂ k₂ hm ∘ secondLabel = Quot.mk _ ∘ oldSecond f₂ k₂ from
      funext (squareMap_secondLabel hm hd hf)]

/-- The image of a vertex of the new second face. -/
theorem vertexEquiv_upper (q : TriangleVertex m) :
    vertexEquiv hf hd hle (Quot.mk _ (f₂, rotate k₂ q)) =
      squareMap side f₁ k₁ f₂ k₂ hm (Flip.upper firstLabel secondLabel q) := by
  rw [vertexEquiv_mk, toOld_snd hf, map_upper (Quot.mk (VertexGlued side m)),
    map_upper (squareMap side f₁ k₁ f₂ k₂ hm),
    show squareMap side f₁ k₁ f₂ k₂ hm ∘ firstLabel = Quot.mk _ ∘ oldFirst f₁ k₁ from
      funext (squareMap_firstLabel hm),
    show squareMap side f₁ k₁ f₂ k₂ hm ∘ secondLabel = Quot.mk _ ∘ oldSecond f₂ k₂ from
      funext (squareMap_secondLabel hm hd hf)]

variable [Fintype F]

omit hd hf hle in
open Classical in
/-- The arrows of the faces outside the square. -/
noncomputable def squareRest (side : F → Fin 3 → E) (f₁ f₂ : F) (m : ℕ) :
    Matrix (Quot (VertexGlued side m)) (Quot (VertexGlued side m)) ℤ :=
  ∑ f ∈ (Finset.univ.erase f₁).erase f₂,
    amalgamate (fun p => Quot.mk (VertexGlued side m) (f, p)) (innerArrows m)

open Classical in
/-- **The matrix before the exchange is an amalgam of the matrix of the square.** -/
theorem isAmalgam_square :
    IsAmalgam (squareMap side f₁ k₁ f₂ k₂ hm) {u | IsInner (m : ℤ) u.1}
      (squareRest side f₁ f₂ m)
      (amalgamate firstLabel (innerArrows m) + amalgamate secondLabel (innerArrows m))
      (vertexExchange side m) where
  alone u hu i h := eq_of_squareMap_eq hm hd hf hle hu h
  rest u hu a := by
    have hz : ∀ f ∈ (Finset.univ.erase f₁).erase f₂, ∀ p : TriangleVertex m,
        Quot.mk _ (f, p) ≠ squareMap side f₁ k₁ f₂ k₂ hm u := by
      intro f hf' p h
      simp only [Finset.mem_erase] at hf'
      rcases (rep_of_isInner hm hd hf hle hu rfl h).1 with ⟨q, hq, -⟩ | ⟨q, hq, -⟩
      exacts [hf'.2.1 (congrArg Prod.fst hq), hf'.1 (congrArg Prod.fst hq)]
    constructor <;> simp only [squareRest, Matrix.sum_apply] <;>
      refine Finset.sum_eq_zero fun f hf' => ?_ <;> simp [amalgamate, hz f hf']
  eq_add a b := by
    rw [← Matrix.add_apply]
    refine congrFun (congrFun ?_ a) b
    rw [amalgamate_add, amalgamate_amalgamate, amalgamate_amalgamate, vertexExchange, squareRest,
      show squareMap side f₁ k₁ f₂ k₂ hm ∘ firstLabel = _ from funext (squareMap_firstLabel hm),
      show squareMap side f₁ k₁ f₂ k₂ hm ∘ secondLabel = _ from
        funext (squareMap_secondLabel hm hd hf),
      show (fun q => Quot.mk (VertexGlued side m) (oldFirst f₁ k₁ q)) =
        (fun p => Quot.mk (VertexGlued side m) (f₁, p)) ∘ rotate (k₁ + 1) from rfl,
      show (fun q => Quot.mk (VertexGlued side m) (oldSecond f₂ k₂ q)) =
        (fun p => Quot.mk (VertexGlued side m) (f₂, p)) ∘ rotate (k₂ + 1) from rfl,
      amalgamate_comp_equiv (fun p => Quot.mk (VertexGlued side m) (f₁, p)) (rotate (k₁ + 1)) _ _
        (innerArrows_rotate (k₁ + 1)),
      amalgamate_comp_equiv (fun p => Quot.mk (VertexGlued side m) (f₂, p)) (rotate (k₂ + 1)) _ _
        (innerArrows_rotate (k₂ + 1)),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f₁),
      ← Finset.add_sum_erase (Finset.univ.erase f₁) _
        (Finset.mem_erase.2 ⟨hf.symm, Finset.mem_univ f₂⟩)]
    abel

open Classical in
/-- **The matrix after the exchange**, read at the places before it. -/
theorem vertexExchange_flipSide (a b : Quot (VertexGlued side m)) :
    vertexExchange (Surface.flipSide side f₁ k₁ f₂ k₂) m ((vertexEquiv hf hd hle).symm a)
        ((vertexEquiv hf hd hle).symm b) =
      squareRest side f₁ f₂ m a b + amalgamate (squareMap side f₁ k₁ f₂ k₂ hm)
        (amalgamate (Flip.upper firstLabel secondLabel) (innerArrows m) +
          amalgamate (Flip.lower firstLabel secondLabel) (innerArrows m)) a b := by
  set σ := vertexEquiv hf hd hle (m := m)
  have hterm : ∀ (T : TriangleVertex m → Quot (VertexGlued (Surface.flipSide side f₁ k₁ f₂ k₂) m)),
      amalgamate T (innerArrows m) (σ.symm a) (σ.symm b) =
        amalgamate (σ ∘ T) (innerArrows m) a b := fun T => by
    simp [amalgamate, ← Equiv.eq_symm_apply]
  have e₁ : amalgamate (fun p => σ (Quot.mk _ (f₁, p))) (innerArrows m) =
      amalgamate (squareMap side f₁ k₁ f₂ k₂ hm ∘ Flip.lower firstLabel secondLabel)
        (innerArrows m) :=
    (amalgamate_comp_equiv _ (rotate k₁) _ _ (innerArrows_rotate k₁)).symm.trans
      (congrArg (amalgamate · _) (funext fun q => vertexEquiv_lower hm hd hf hle q))
  have e₂ : amalgamate (fun p => σ (Quot.mk _ (f₂, p))) (innerArrows m) =
      amalgamate (squareMap side f₁ k₁ f₂ k₂ hm ∘ Flip.upper firstLabel secondLabel)
        (innerArrows m) :=
    (amalgamate_comp_equiv _ (rotate k₂) _ _ (innerArrows_rotate k₂)).symm.trans
      (congrArg (amalgamate · _) (funext fun q => vertexEquiv_upper hm hd hf hle q))
  rw [vertexExchange, Matrix.sum_apply, Finset.sum_congr rfl fun f _ => hterm _,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ f₁),
    ← Finset.add_sum_erase (Finset.univ.erase f₁) _
      (Finset.mem_erase.2 ⟨hf.symm, Finset.mem_univ f₂⟩),
    amalgamate_add, amalgamate_amalgamate, amalgamate_amalgamate, Matrix.add_apply, ← e₁, ← e₂,
    squareRest, Matrix.sum_apply]
  simp only [Function.comp_def]
  rw [Finset.sum_congr rfl fun f hf' => ?_]
  · ring
  simp only [Finset.mem_erase] at hf'
  simp only [σ, vertexEquiv_mk, toOld_of_ne hf'.2.1 hf'.1]

end SideFlip

end GarsideBaxter.DonaldsonThomas
