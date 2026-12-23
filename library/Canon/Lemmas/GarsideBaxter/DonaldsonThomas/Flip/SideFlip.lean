import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Flip.SideIso
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange

/-!
# The vertices of an exchanged square

A diagonal exchange keeps every vertex of the `m`-triangulation in its place: the new faces are
`Cluster.Flip.lower` and `Cluster.Flip.upper` of the two old ones, the other faces stay. This
gives a bijection of the inner vertices after the exchange with those before.

The old faces `f₁`, `f₂`, glued along their sides `k₁`, `k₂`, are read as `NSW` and `SNE`; after
the exchange `f₁` is `ESW` and `f₂` is `WNE`, each from its corner `k₁`, `k₂`.

* `GarsideBaxter.DonaldsonThomas.SideFlip.oldFirst`, `oldSecond`: the two old faces.
* `GarsideBaxter.DonaldsonThomas.SideFlip.vertexEquiv`: the bijection of all vertices.
* `GarsideBaxter.DonaldsonThomas.SideFlip.innerVertexEquiv`: the bijection of inner vertices.
-/

open Cluster

namespace GarsideBaxter.DonaldsonThomas

variable {m : ℕ} {F E : Type*}

/-- The weights at the corner `d` of a turned vertex. -/
theorem faceWeight_rotate_self (d : Fin 3) (q : TriangleVertex m) :
    faceWeight (rotate d q) d = q.x := by
  simpa [faceWeight] using faceWeight_rotate d q 0

/-- The weights at the corner after `d` of a turned vertex. -/
theorem faceWeight_rotate_one (d : Fin 3) (q : TriangleVertex m) :
    faceWeight (rotate d q) (d + 1) = q.z := by
  simpa [faceWeight, add_comm] using faceWeight_rotate d q 1

/-- The weights at the third corner of a turned vertex. -/
theorem faceWeight_rotate_two (d : Fin 3) (q : TriangleVertex m) :
    faceWeight (rotate d q) (d + 2) = q.y := by
  simpa [faceWeight, add_comm] using faceWeight_rotate d q 2

/-- Sums of small numbers in `Fin 3`. -/
theorem fin_three_shift (k : Fin 3) :
    k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by
  fin_cases k <;> decide

namespace SideFlip

variable (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)

/-- The old first face, read as `NSW`. -/
def oldFirst (q : TriangleVertex m) : F × TriangleVertex m := (f₁, rotate (k₁ + 1) q)

/-- The old second face, read as `SNE`. -/
def oldSecond (q : TriangleVertex m) : F × TriangleVertex m := (f₂, rotate (k₂ + 1) q)

variable [DecidableEq F]

/-- A vertex of a face after the exchange, in a face before it. -/
def toOld (a : F × TriangleVertex m) : F × TriangleVertex m :=
  if a.1 = f₁ then Flip.lower (oldFirst f₁ k₁) (oldSecond f₂ k₂) ((rotate k₁).symm a.2)
  else if a.1 = f₂ then Flip.upper (oldFirst f₁ k₁) (oldSecond f₂ k₂) ((rotate k₂).symm a.2)
  else a

/-- The vertex of the face `ESW` or `WNE` in the part of an old face near its corner `x`. -/
def nearFirst (q : TriangleVertex m) (h : q.x ≤ q.y) : TriangleVertex m :=
  .of q.x (q.y - q.x) (q.z + q.x) (by have := q.valid; omega)

/-- The vertex of the face `ESW` or `WNE` in the part of an old face near its corner `y`. -/
def nearSecond (q : TriangleVertex m) (h : q.y ≤ q.x) : TriangleVertex m :=
  .of (q.z + q.y) (q.x - q.y) q.y (by have := q.valid; omega)

/-- A vertex of the old first face in a face after the exchange. -/
def fromFirst (q : TriangleVertex m) : F × TriangleVertex m :=
  if h : q.x ≤ q.y then (f₁, rotate k₁ (nearFirst q h))
  else (f₂, rotate k₂ (nearSecond q (le_of_not_ge h)))

/-- A vertex of the old second face in a face after the exchange. -/
def fromSecond (q : TriangleVertex m) : F × TriangleVertex m :=
  if h : q.y ≤ q.x then (f₁, rotate k₁ (nearSecond q h))
  else (f₂, rotate k₂ (nearFirst q (le_of_not_ge h)))

/-- A vertex of a face before the exchange, in a face after it. -/
def toNew (a : F × TriangleVertex m) : F × TriangleVertex m :=
  if a.1 = f₁ then fromFirst f₁ k₁ f₂ k₂ ((rotate (k₁ + 1)).symm a.2)
  else if a.1 = f₂ then fromSecond f₁ k₁ f₂ k₂ ((rotate (k₂ + 1)).symm a.2)
  else a

variable {f₁ k₁ f₂ k₂}

/-- The new first face goes to `lower`. -/
theorem toOld_fst (q : TriangleVertex m) :
    toOld f₁ k₁ f₂ k₂ (f₁, rotate k₁ q) = Flip.lower (oldFirst f₁ k₁) (oldSecond f₂ k₂) q := by
  simp [toOld]

/-- The new second face goes to `upper`. -/
theorem toOld_snd (hf : f₁ ≠ f₂) (q : TriangleVertex m) :
    toOld f₁ k₁ f₂ k₂ (f₂, rotate k₂ q) = Flip.upper (oldFirst f₁ k₁) (oldSecond f₂ k₂) q := by
  simp [toOld, hf.symm]

/-- The old first face goes to `fromFirst`. -/
theorem toNew_fst (q : TriangleVertex m) :
    toNew f₁ k₁ f₂ k₂ (oldFirst f₁ k₁ q) = fromFirst f₁ k₁ f₂ k₂ q := by
  simp [toNew, oldFirst]

/-- The old second face goes to `fromSecond`. -/
theorem toNew_snd (hf : f₁ ≠ f₂) (q : TriangleVertex m) :
    toNew f₁ k₁ f₂ k₂ (oldSecond f₂ k₂ q) = fromSecond f₁ k₁ f₂ k₂ q := by
  simp [toNew, oldSecond, hf.symm]

/-- The other faces stay. -/
theorem toOld_of_ne {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (p : TriangleVertex m) :
    toOld f₁ k₁ f₂ k₂ (f, p) = (f, p) := by
  simp [toOld, h₁, h₂]

/-- The other faces stay. -/
theorem toNew_of_ne {f : F} (h₁ : f ≠ f₁) (h₂ : f ≠ f₂) (p : TriangleVertex m) :
    toNew f₁ k₁ f₂ k₂ (f, p) = (f, p) := by
  simp [toNew, h₁, h₂]

/-- A vertex is on a face of the square or on another one. -/
theorem cases_face (a : F × TriangleVertex m) (d₁ d₂ : Fin 3) :
    (∃ q, a = (f₁, rotate d₁ q)) ∨ (∃ q, a = (f₂, rotate d₂ q)) ∨ (a.1 ≠ f₁ ∧ a.1 ≠ f₂) := by
  by_cases h₁ : a.1 = f₁
  · exact Or.inl ⟨(rotate d₁).symm a.2, Prod.ext h₁ (Equiv.apply_symm_apply _ _).symm⟩
  by_cases h₂ : a.1 = f₂
  · exact Or.inr (Or.inl ⟨(rotate d₂).symm a.2, Prod.ext h₂ (Equiv.apply_symm_apply _ _).symm⟩)
  · exact Or.inr (Or.inr ⟨h₁, h₂⟩)

end SideFlip

/-- The map `φ` of vertices of faces carries the side `q`, other than the glued sides `d₁`, `d₂`,
onto the side `π q`, keeping the weights, and the labelling follows `π`. -/
structure IsSideMap (side side' : F → Fin 3 → E) (φ : F × TriangleVertex m → F × TriangleVertex m)
    (π : Equiv.Perm (F × Fin 3)) (d₁ d₂ : F × Fin 3) : Prop where
  /-- The labelling follows the permutation of sides. -/
  side_eq : ∀ q, side' (π q).1 (π q).2 = side q.1 q.2
  /-- The two special sides are glued. -/
  diag : side d₁.1 d₁.2 = side d₂.1 d₂.2
  /-- The two special sides are different. -/
  diag_ne : d₁ ≠ d₂
  /-- No edge is a side three times. -/
  le_two : Surface.SideLeTwo side
  /-- Vertices glued along the special sides stay glued. -/
  map_diag : ∀ p r : TriangleVertex m, faceWeight p (d₁.2 + 2) = 0 → faceWeight r (d₂.2 + 2) = 0 →
    faceWeight r d₂.2 = faceWeight p (d₁.2 + 1) →
      Quot.mk (VertexGlued side' m) (φ (d₁.1, p)) = Quot.mk _ (φ (d₂.1, r))
  /-- The other sides are carried along. -/
  map_side : ∀ q, q ≠ d₁ → q ≠ d₂ → ∀ p : TriangleVertex m, faceWeight p (q.2 + 2) = 0 →
    (φ (q.1, p)).1 = (π q).1 ∧ faceWeight (φ (q.1, p)).2 ((π q).2 + 2) = 0 ∧
      faceWeight (φ (q.1, p)).2 (π q).2 = faceWeight p q.2

namespace IsSideMap

variable {side side' : F → Fin 3 → E} {φ : F × TriangleVertex m → F × TriangleVertex m}
  {π : Equiv.Perm (F × Fin 3)} {d₁ d₂ : F × Fin 3}

/-- Glued vertices keep one class. -/
theorem mk_eq (h : IsSideMap side side' φ π d₁ d₂) {a b : F × TriangleVertex m}
    (hab : VertexGlued side m a b) :
    Quot.mk (VertexGlued side' m) (φ a) = Quot.mk _ (φ b) := by
  obtain ⟨f, p⟩ := a
  obtain ⟨g, r⟩ := b
  obtain ⟨k, l, hne, hs, hp, hr, e₁, e₂⟩ := hab
  have hpartner : ∀ {q q' d d' : F × Fin 3}, q ≠ q' → side q.1 q.2 = side q'.1 q'.2 →
      d ≠ d' → side d.1 d.2 = side d'.1 d'.2 → q = d → q' = d' := by
    intro q q' d d' hqq hq hdd hd hqd
    subst hqd
    rcases h.le_two q' q d' hq.symm hd with h' | h' | h'
    · exact absurd h'.symm hqq
    · exact absurd h' hdd
    · exact h'
  by_cases h1 : (f, k) = d₁
  · obtain rfl := hpartner (q' := (g, l)) hne hs h.diag_ne h.diag h1
    subst h1
    exact h.map_diag p r hp hr e₁
  by_cases h2 : (f, k) = d₂
  · obtain rfl := hpartner (q' := (g, l)) hne hs h.diag_ne.symm h.diag.symm h2
    subst h2
    exact (h.map_diag r p hr hp e₂.symm).symm
  have h1' : (g, l) ≠ d₁ := fun e => h2 (hpartner (q' := (f, k)) (Ne.symm hne) hs.symm h.diag_ne
    h.diag e)
  have h2' : (g, l) ≠ d₂ := fun e => h1 (hpartner (q' := (f, k)) (Ne.symm hne) hs.symm
    h.diag_ne.symm h.diag.symm e)
  obtain ⟨hf, hp', hp''⟩ := h.map_side (f, k) h1 h2 p hp
  obtain ⟨hg, hr', hr''⟩ := h.map_side (g, l) h1' h2' r hr
  refine Quot.sound
    ⟨(π (f, k)).2, (π (g, l)).2, fun e => hne (π.injective ?_), ?_, hp', hr', ?_, ?_⟩
  · rw [hf, hg] at e
    exact e
  · rw [hf, hg, h.side_eq, h.side_eq]
    exact hs
  all_goals
    have := sum_faceWeight p k
    have := sum_faceWeight r l
    have := sum_faceWeight (φ (f, p)).2 (π (f, k)).2
    have := sum_faceWeight (φ (g, r)).2 (π (g, l)).2
    simp only at *
    omega

/-- A class whose image is inner is inner. -/
theorem isInner (h : IsSideMap side side' φ π d₁ d₂) {v : Quot (VertexGlued side m)}
    {v' : Quot (VertexGlued side' m)}
    (hv : ∀ a, Quot.mk _ a = v → Quot.mk _ (φ a) = v')
    (hin : ∀ a, Quot.mk _ a = v' → ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 →
      ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side' q.1 q.2 = side' a.1 k) :
    ∀ a, Quot.mk _ a = v → ∀ k : Fin 3, faceWeight a.2 (k + 2) = 0 →
      ∃ q : F × Fin 3, q ≠ (a.1, k) ∧ side q.1 q.2 = side a.1 k := by
  rintro ⟨f, p⟩ ha k hk
  by_cases h1 : (f, k) = d₁
  · subst h1
    exact ⟨d₂, h.diag_ne.symm, h.diag.symm⟩
  by_cases h2 : (f, k) = d₂
  · subst h2
    exact ⟨d₁, h.diag_ne, h.diag⟩
  obtain ⟨hf, hp, -⟩ := h.map_side (f, k) h1 h2 p hk
  obtain ⟨q', hne, hs⟩ := hin _ (hv _ ha) _ hp
  obtain ⟨q, rfl⟩ := π.surjective q'
  rw [hf] at hne hs
  refine ⟨q, fun e => hne (by rw [e]), ?_⟩
  rwa [h.side_eq, h.side_eq] at hs

end IsSideMap

namespace SideFlip

variable [DecidableEq F] {side : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
  (hf : f₁ ≠ f₂) (hd : side f₁ k₁ = side f₂ k₂) (hle : Surface.SideLeTwo side)
include hf hd hle

open Surface.DiagonalExchange in
/-- The vertices after the exchange are carried to those before. -/
theorem isSideMap_toOld :
    IsSideMap (Surface.flipSide side f₁ k₁ f₂ k₂) side (toOld f₁ k₁ f₂ k₂ (m := m))
      (perm f₁ k₁ f₂ k₂) (f₁, k₁) (f₂, k₂) where
  side_eq q := (flipSide_eq k₁ k₂ side hf q).symm
  diag := flipSide_diag hf hd
  diag_ne h := hf (congrArg Prod.fst h)
  le_two := sideLeTwo_flipSide k₁ k₂ hf hle
  map_diag p r hp hr e := by
    obtain ⟨q, rfl⟩ := (rotate k₁).surjective p
    obtain ⟨q', rfl⟩ := (rotate k₂).surjective r
    simp only [faceWeight_rotate_two, faceWeight_rotate_self, faceWeight_rotate_one] at hp hr e
    have := q.valid
    have := q'.valid
    rw [toOld_fst, toOld_snd hf, Flip.lower, Flip.upper]
    refine congrArg _ ?_
    by_cases h : q.x ≤ q.z
    · rw [dif_pos h, dif_pos (by omega)]
      refine congrArg _ ?_
      ext <;> simp only <;> omega
    · rw [dif_neg h, dif_neg (by omega)]
      refine congrArg _ ?_
      ext <;> simp only <;> omega
  map_side := by
    rintro ⟨f, k⟩ h1 h2 p hp
    obtain ⟨a1, a2, a3, a4⟩ := fin_three_shift k₁
    obtain ⟨b1, b2, b3, b4⟩ := fin_three_shift k₂
    by_cases hf1 : f = f₁
    · subst hf1
      obtain ⟨q, rfl⟩ := (rotate k₁).surjective p
      have := q.valid
      rw [toOld_fst, Flip.lower]
      rcases Surface.fin_three_cases k₁ k with rfl | rfl | rfl
      · exact absurd rfl h1
      · simp only [a2, faceWeight_rotate_self] at hp
        rw [dif_pos (by omega), perm_fst_add_one k₁ k₂ hf]
        refine ⟨rfl, ?_⟩
        simp only [oldFirst, a4, faceWeight_rotate_self, faceWeight_rotate_one]
        constructor
        · omega
        · rw [← a1, faceWeight_rotate_one]
          dsimp only
          omega
      · simp only [a4, faceWeight_rotate_one] at hp
        rw [dif_neg (by omega), perm_fst_add_two k₁ k₂ hf]
        refine ⟨rfl, ?_⟩
        simp only [oldSecond, faceWeight_rotate_two, faceWeight_rotate_self]
        omega
    by_cases hf2 : f = f₂
    · subst hf2
      obtain ⟨q, rfl⟩ := (rotate k₂).surjective p
      have := q.valid
      rw [toOld_snd hf, Flip.upper]
      rcases Surface.fin_three_cases k₂ k with rfl | rfl | rfl
      · exact absurd rfl h2
      · simp only [b2, faceWeight_rotate_self] at hp
        rw [dif_neg (by omega), perm_snd_add_one k₁ k₂ hf]
        refine ⟨rfl, ?_⟩
        simp only [oldSecond, b4, faceWeight_rotate_self, faceWeight_rotate_one]
        constructor
        · omega
        · rw [← b1, faceWeight_rotate_one]
          dsimp only
          omega
      · simp only [b4, faceWeight_rotate_one] at hp
        rw [dif_pos (by omega), perm_snd_add_two k₁ k₂]
        refine ⟨rfl, ?_⟩
        simp only [oldFirst, faceWeight_rotate_two, faceWeight_rotate_self]
        omega
    · rw [toOld_of_ne hf1 hf2, perm_of_ne] <;> simp_all [Prod.ext_iff]

omit hle in
/-- Going back and forth after the exchange does not change the class of a vertex. -/
theorem mk_toNew_toOld (a : F × TriangleVertex m) :
    Quot.mk (VertexGlued (Surface.flipSide side f₁ k₁ f₂ k₂) m)
      (toNew f₁ k₁ f₂ k₂ (toOld f₁ k₁ f₂ k₂ a)) = Quot.mk _ a := by
  rcases cases_face (f₁ := f₁) (f₂ := f₂) a k₁ k₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨h₁, h₂⟩
  · have := q.valid
    rw [toOld_fst, Flip.lower]
    refine congrArg _ ?_
    split_ifs with h
    · rw [toNew_fst, fromFirst, dif_pos (by simp only; omega)]
      refine congrArg (fun r => (f₁, rotate k₁ r)) ?_
      ext <;> simp only [nearFirst] <;> omega
    · rw [toNew_snd hf, fromSecond, dif_pos (by simp only; omega)]
      refine congrArg (fun r => (f₁, rotate k₁ r)) ?_
      ext <;> simp only [nearSecond] <;> omega
  · have := q.valid
    rw [toOld_snd hf, Flip.upper]
    by_cases hy : q.y = 0
    · have hglue : Quot.mk (VertexGlued (Surface.flipSide side f₁ k₁ f₂ k₂) m)
          (f₁, rotate k₁ (.of q.z 0 q.x (by omega))) = Quot.mk _ (f₂, rotate k₂ q) := by
        refine Quot.sound ⟨k₁, k₂, fun e => hf (congrArg Prod.fst e),
          Surface.DiagonalExchange.flipSide_diag hf hd, ?_⟩
        simp only [faceWeight_rotate_two, faceWeight_rotate_self, faceWeight_rotate_one]
        exact ⟨trivial, hy, trivial, trivial⟩
      refine Eq.trans (congrArg _ ?_) hglue
      split_ifs with h
      · rw [toNew_fst, fromFirst, dif_pos (by simp only; omega)]
        refine congrArg (fun r => (f₁, rotate k₁ r)) ?_
        ext <;> simp only [nearFirst] <;> omega
      · rw [toNew_snd hf, fromSecond, dif_pos (by simp only; omega)]
        refine congrArg (fun r => (f₁, rotate k₁ r)) ?_
        ext <;> simp only [nearSecond] <;> omega
    · refine congrArg _ ?_
      split_ifs with h
      · rw [toNew_fst, fromFirst, dif_neg (by simp only; omega)]
        refine congrArg (fun r => (f₂, rotate k₂ r)) ?_
        ext <;> simp only [nearSecond] <;> omega
      · rw [toNew_snd hf, fromSecond, dif_neg (by simp only; omega)]
        refine congrArg (fun r => (f₂, rotate k₂ r)) ?_
        ext <;> simp only [nearFirst] <;> omega
  · obtain ⟨f, p⟩ := a
    rw [toOld_of_ne h₁ h₂, toNew_of_ne h₁ h₂]

omit hle in
/-- Going forth and back before the exchange does not change the class of a vertex. -/
theorem mk_toOld_toNew (a : F × TriangleVertex m) :
    Quot.mk (VertexGlued side m) (toOld f₁ k₁ f₂ k₂ (toNew f₁ k₁ f₂ k₂ a)) = Quot.mk _ a := by
  rcases cases_face (f₁ := f₁) (f₂ := f₂) a (k₁ + 1) (k₂ + 1) with
    ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨h₁, h₂⟩
  · have := q.valid
    rw [← oldFirst, toNew_fst, fromFirst]
    refine congrArg _ ?_
    split_ifs with h
    · rw [toOld_fst, Flip.lower, dif_pos (by simp only [nearFirst]; omega)]
      refine congrArg _ ?_
      ext <;> simp only [nearFirst] <;> omega
    · rw [toOld_snd hf, Flip.upper, dif_pos (by simp only [nearSecond]; omega)]
      refine congrArg _ ?_
      ext <;> simp only [nearSecond] <;> omega
  · have := q.valid
    rw [← oldSecond, toNew_snd hf, fromSecond]
    by_cases hz : q.z = 0
    · have hglue : Quot.mk (VertexGlued side m) (oldFirst f₁ k₁ (.of q.y q.x 0 (by omega))) =
          Quot.mk _ (oldSecond f₂ k₂ q) := by
        refine Quot.sound ⟨k₁, k₂, fun e => hf (congrArg Prod.fst e), hd, ?_⟩
        obtain ⟨a1, a2, -, -⟩ := fin_three_shift k₁
        obtain ⟨b1, b2, -, -⟩ := fin_three_shift k₂
        have e₁ := faceWeight_rotate_two (k₁ + 1) (TriangleVertex.of (m := m) q.y q.x 0 (by omega))
        have e₂ := faceWeight_rotate_one (k₁ + 1) (TriangleVertex.of (m := m) q.y q.x 0 (by omega))
        have e₃ := faceWeight_rotate_two (k₂ + 1) q
        have e₄ := faceWeight_rotate_one (k₂ + 1) q
        simp only [oldFirst, oldSecond, a1, a2, b1, b2, faceWeight_rotate_self] at e₁ e₂ e₃ e₄ ⊢
        omega
      refine Eq.trans (congrArg _ ?_) hglue
      split_ifs with h
      · rw [toOld_fst, Flip.lower, dif_pos (by simp only [nearSecond]; omega)]
        refine congrArg _ ?_
        ext <;> simp only [nearSecond] <;> omega
      · rw [toOld_snd hf, Flip.upper, dif_pos (by simp only [nearFirst]; omega)]
        refine congrArg _ ?_
        ext <;> simp only [nearFirst] <;> omega
    · refine congrArg _ ?_
      split_ifs with h
      · rw [toOld_fst, Flip.lower, dif_neg (by simp only [nearSecond]; omega)]
        refine congrArg _ ?_
        ext <;> simp only [nearSecond] <;> omega
      · rw [toOld_snd hf, Flip.upper, dif_neg (by simp only [nearFirst]; omega)]
        refine congrArg _ ?_
        ext <;> simp only [nearFirst] <;> omega
  · obtain ⟨f, p⟩ := a
    rw [toNew_of_ne h₁ h₂, toOld_of_ne h₁ h₂]

open Surface.DiagonalExchange in
/-- The vertices before the exchange are carried to those after. -/
theorem isSideMap_toNew :
    IsSideMap side (Surface.flipSide side f₁ k₁ f₂ k₂) (toNew f₁ k₁ f₂ k₂ (m := m))
      (perm f₁ k₁ f₂ k₂).symm (f₁, k₁) (f₂, k₂) where
  side_eq q := by rw [flipSide_eq k₁ k₂ side hf, Equiv.apply_symm_apply]
  diag := hd
  diag_ne h := hf (congrArg Prod.fst h)
  le_two := hle
  map_diag p r hp hr e := by
    obtain ⟨q, rfl⟩ := (rotate (k₁ + 1)).surjective p
    obtain ⟨q', rfl⟩ := (rotate (k₂ + 1)).surjective r
    obtain ⟨a1, a2, -, -⟩ := fin_three_shift k₁
    obtain ⟨b1, b2, -, -⟩ := fin_three_shift k₂
    have := q.valid
    have := q'.valid
    have e₁ := faceWeight_rotate_one (k₁ + 1) q
    have e₃ := faceWeight_rotate_one (k₂ + 1) q'
    have e₂ := faceWeight_rotate_two (k₂ + 1) q'
    simp only [a1, b1, b2, faceWeight_rotate_self] at e₁ e₂ e₃ e hp hr
    rw [← oldFirst, ← oldSecond, toNew_fst, toNew_snd hf, fromFirst, fromSecond]
    refine congrArg _ ?_
    by_cases h : q.x ≤ q.y
    · rw [dif_pos h, dif_pos (by omega)]
      refine congrArg (fun r => (f₁, rotate k₁ r)) ?_
      ext <;> simp only [nearFirst, nearSecond] <;> omega
    · rw [dif_neg h, dif_neg (by omega)]
      refine congrArg (fun r => (f₂, rotate k₂ r)) ?_
      ext <;> simp only [nearFirst, nearSecond] <;> omega
  map_side := by
    rintro ⟨f, k⟩ h1 h2 p hp
    obtain ⟨a1, a2, a3, a4⟩ := fin_three_shift k₁
    obtain ⟨b1, b2, b3, b4⟩ := fin_three_shift k₂
    by_cases hf1 : f = f₁
    · subst hf1
      obtain ⟨q, rfl⟩ := (rotate (k₁ + 1)).surjective p
      have := q.valid
      have e₁ := faceWeight_rotate_one (k₁ + 1) q
      have e₂ := faceWeight_rotate_two (k₁ + 1) q
      simp only [a1, a2] at e₁ e₂
      rw [← oldFirst, toNew_fst, fromFirst]
      rcases Surface.fin_three_cases k₁ k with rfl | rfl | rfl
      · exact absurd rfl h1
      · simp only [a2] at hp
        rw [dif_neg (by omega), (Equiv.symm_apply_eq _).2 (perm_snd_add_two k₁ k₂).symm]
        refine ⟨rfl, ?_⟩
        simp only [b4, faceWeight_rotate_one, faceWeight_rotate_two, nearSecond,
          faceWeight_rotate_self]
        omega
      · simp only [a4, faceWeight_rotate_self] at hp
        rw [dif_pos (by omega), (Equiv.symm_apply_eq _).2 (perm_fst_add_one k₁ k₂ hf).symm]
        refine ⟨rfl, ?_⟩
        simp only [a2, faceWeight_rotate_one, faceWeight_rotate_self, nearFirst]
        omega
    by_cases hf2 : f = f₂
    · subst hf2
      obtain ⟨q, rfl⟩ := (rotate (k₂ + 1)).surjective p
      have := q.valid
      have e₁ := faceWeight_rotate_one (k₂ + 1) q
      have e₂ := faceWeight_rotate_two (k₂ + 1) q
      simp only [b1, b2] at e₁ e₂
      rw [← oldSecond, toNew_snd hf, fromSecond]
      rcases Surface.fin_three_cases k₂ k with rfl | rfl | rfl
      · exact absurd rfl h2
      · simp only [b2] at hp
        rw [dif_pos (by omega), (Equiv.symm_apply_eq _).2 (perm_fst_add_two k₁ k₂ hf).symm]
        refine ⟨rfl, ?_⟩
        simp only [a4, faceWeight_rotate_one, faceWeight_rotate_two, nearSecond,
          faceWeight_rotate_self]
        omega
      · simp only [b4, faceWeight_rotate_self] at hp
        rw [dif_neg (by omega), (Equiv.symm_apply_eq _).2 (perm_snd_add_one k₁ k₂ hf).symm]
        refine ⟨rfl, ?_⟩
        simp only [b2, faceWeight_rotate_one, faceWeight_rotate_self, nearFirst]
        omega
    · rw [toNew_of_ne hf1 hf2, show (perm f₁ k₁ f₂ k₂).symm (f, k) = (f, k) from
        (Equiv.symm_apply_eq _).2 (perm_of_ne k₁ k₂ (by simp [hf1]) (by simp [hf1])
          (by simp [hf2]) (by simp [hf2])).symm]
      exact ⟨rfl, hp, rfl⟩

/-- The vertices after the exchange and before it. -/
def vertexEquiv :
    Quot (VertexGlued (Surface.flipSide side f₁ k₁ f₂ k₂) m) ≃ Quot (VertexGlued side m) where
  toFun := Quot.lift (fun a => Quot.mk _ (toOld f₁ k₁ f₂ k₂ a))
    fun _ _ h => (isSideMap_toOld hf hd hle).mk_eq h
  invFun := Quot.lift (fun a => Quot.mk _ (toNew f₁ k₁ f₂ k₂ a))
    fun _ _ h => (isSideMap_toNew hf hd hle).mk_eq h
  left_inv := Quot.ind fun a => mk_toNew_toOld hf hd a
  right_inv := Quot.ind fun a => mk_toOld_toNew hf hd a

/-- The image of the class of a vertex of a face. -/
theorem vertexEquiv_mk (a : F × TriangleVertex m) :
    vertexEquiv hf hd hle (Quot.mk _ a) = Quot.mk _ (toOld f₁ k₁ f₂ k₂ a) := rfl

/-- **The inner vertices after the exchange and before it.** -/
def innerVertexEquiv :
    InnerVertex (Surface.flipSide side f₁ k₁ f₂ k₂) m ≃ InnerVertex side m :=
  (vertexEquiv hf hd hle).subtypeEquiv fun _ =>
    ⟨fun h => (isSideMap_toNew hf hd hle).isInner
        (fun a ha => ((vertexEquiv hf hd hle).symm_apply_eq (x := Quot.mk _ a)).2 ha) h,
      fun h => (isSideMap_toOld hf hd hle).isInner
        (fun _ ha => congrArg (vertexEquiv hf hd hle) ha) h⟩

end SideFlip

end GarsideBaxter.DonaldsonThomas
