/-
The faces of a third move with a thick edge at the first or at the last crossing.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeMaps
import Canon.Lemmas.FloerLinks.Sweep.ThirdStep

/-!
# Faces of natural cubes with a thick edge at an outer crossing

The corners of a cube with a thick edge at `a`, or at `c`, form a complex with the steps among
them.  By the splitting of the middle corner, and the turn, it contracts to the kernel at the top
and one upper pair.  So a map of such faces is a multiple of that of a matching, up to a homotopy
on the faces, once it is so on these two.

* `FurtherProofs.LasagnaBraid.IsFaceMap`: the map makes nothing on a face from outside one.
* `FurtherProofs.LasagnaBraid.firstFaceProj`, `FurtherProofs.LasagnaBraid.lastFaceProj`: the
  projections on the small faces, `proj_eq_first` and `proj_eq_last` their homotopies.
* `FurtherProofs.LasagnaBraid.exists_faceHomotopy`: maps of faces through their small parts.
* `FurtherProofs.LasagnaBraid.last_to_first`, `FurtherProofs.LasagnaBraid.first_to_last`: the
  small parts of the matching.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

section Entries

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type}
  [∀ x, AddCommGroup (S x)] [∀ x, Module R (S x)]
  [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]

/-- Nothing at a corner of the face at `j` comes from corners off the face at `i`. -/
def IsFaceMap (i j : Fin 3) (φ : (∀ x, S x) →ₗ[R] ∀ y, S' y) : Prop :=
  ∀ a, (∀ x, x.mask i = 1 → a x = 0) → ∀ y, y.mask j = 1 → φ a y = 0

/-- A face map sees only the face. -/
theorem IsFaceMap.congr {i j : Fin 3} {φ : (∀ x, S x) →ₗ[R] ∀ y, S' y} (hφ : IsFaceMap i j φ)
    {a b : ∀ x, S x} (h : ∀ x, x.mask i = 1 → a x = b x) {y : BraidCorner} (hy : y.mask j = 1) :
    φ a y = φ b y :=
  sub_eq_zero.1 (by
    simpa using hφ (a - b) (fun x hx => by simp [h x hx]) y hy)

/-- Components that vanish from off the one face onto the other give a face map. -/
theorem isFaceMap_crossMap {i j : Fin 3} {e : ∀ x y, S x →ₗ[R] S' y}
    (h : ∀ x y, x.mask i = 0 → y.mask j = 1 → e x y = 0) : IsFaceMap i j (crossMap e) := by
  intro a ha y hy
  rw [crossMap_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases Fin.exists_fin_two.1 ⟨x.mask i, rfl⟩ with hx | hx
  · rw [h x y hx hy, LinearMap.zero_apply]
  · rw [ha x hx, map_zero]

variable (S) in
/-- The components of the coordinates on a face. -/
def faceEntry (i : Fin 3) (x y : BraidCorner) : S x →ₗ[R] S y :=
  if h : x = y ∧ y.mask i = 1 then h.1 ▸ LinearMap.id else 0

/-- The coordinates on a face. -/
theorem crossMap_faceEntry (i : Fin 3) (a : ∀ x, S x) (y : BraidCorner) :
    crossMap (faceEntry (R := R) S i) a y = if y.mask i = 1 then a y else 0 := by
  rw [crossMap_apply, Finset.sum_eq_single y
    (fun x _ hx => by rw [faceEntry, dif_neg fun h => hx h.1, LinearMap.zero_apply]) (by simp)]
  unfold faceEntry
  split_ifs with h h' h'
  exacts [rfl, absurd h.2 h', absurd ⟨rfl, h'⟩ h, rfl]

variable (K : BraidCube R (S .abc) (S .ab) (S .ac) (S .bc) (S .a) (S .b) (S .c) (S .none))
  (ρ : S .c →ₗ[R] S .a)

/-- The components of the projection on the small face at `a`. -/
def firstFaceProj : ∀ x y, S x →ₗ[R] S y
  | .abc, .abc => K.topPart
  | .ab, .ab => LinearMap.id
  | .ab, .ac => -(K.G ∘ₗ K.abB)
  | .ac, .ab => K.abcC ∘ₗ K.H
  | .ac, .ac => -(K.G ∘ₗ K.abB ∘ₗ K.abcC ∘ₗ K.H)
  | _, _ => 0

/-- The components of its homotopy. -/
def firstFaceHomotopy : ∀ x y, S x →ₗ[R] S y
  | .ac, .abc => K.H
  | .a, .ac => K.G
  | _, _ => 0

/-- The components of the projection on the small face at `c`, the inverse of the turn given. -/
def lastFaceProj : ∀ x y, S x →ₗ[R] S y
  | .abc, .abc => K.topPart
  | .bc, .bc => LinearMap.id
  | .bc, .ac => -(K.G ∘ₗ ρ ∘ₗ K.bcB)
  | .ac, .bc => K.abcA ∘ₗ K.H
  | .ac, .ac => -(K.G ∘ₗ ρ ∘ₗ K.bcB ∘ₗ K.abcA ∘ₗ K.H)
  | _, _ => 0

/-- The components of its homotopy. -/
def lastFaceHomotopy : ∀ x y, S x →ₗ[R] S y
  | .ac, .abc => K.H
  | .c, .ac => -(K.G ∘ₗ ρ)
  | _, _ => 0

/-- Both stay on their faces. -/
theorem isFaceMap_proj :
    IsFaceMap 0 0 (crossMap (firstFaceProj K)) ∧
      IsFaceMap 0 0 (crossMap (firstFaceHomotopy K)) ∧
      IsFaceMap 2 2 (crossMap (lastFaceProj K ρ)) ∧
      IsFaceMap 2 2 (crossMap (lastFaceHomotopy K ρ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine isFaceMap_crossMap fun x y hx _ => ?_ <;> revert hx <;>
    cases x <;> cases y <;>
    simp [firstFaceProj, firstFaceHomotopy, lastFaceProj, lastFaceHomotopy, BraidCorner.mask]

/-- **The face at `a` contracts to its small part.** -/
theorem proj_eq_first {d : (∀ x, S x) →ₗ[R] ∀ x, S x}
    (hd : ∀ a, toWhole (R := R) (M := fun _ : Unit => S) () (d a) =
      K.total (toWhole (R := R) (M := fun _ : Unit => S) () a))
    (v : ∀ x, S x) {y : BraidCorner} (hy : y.mask 0 = 1) :
    crossMap (firstFaceProj K) v y =
      v y + d (crossMap (firstFaceHomotopy K) v) y + crossMap (firstFaceHomotopy K) (d v) y := by
  have h₁ := hd v
  have h₂ := hd (crossMap (firstFaceHomotopy K) v)
  simp only [toWhole, BraidCube.total, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk.injEq, crossMap_apply, DrawnDiagram.sum_corner, firstFaceHomotopy, LinearMap.zero_apply,
    zero_add, add_zero, map_zero] at h₁ h₂
  obtain ⟨a₁, ⟨a₂, a₃, a₄⟩, ⟨a₅, -, -⟩, -⟩ := h₁
  obtain ⟨b₁, ⟨b₂, b₃, b₄⟩, ⟨b₅, -, -⟩, -⟩ := h₂
  revert hy
  cases y <;> intro hy <;> try (exact absurd hy (by decide))
  · simp [crossMap_apply, DrawnDiagram.sum_corner, firstFaceProj, firstFaceHomotopy, a₁, a₂, a₃,
      a₅, b₁, BraidCube.topPart, sub_eq_add_neg]
  · simp [crossMap_apply, DrawnDiagram.sum_corner, firstFaceProj, firstFaceHomotopy, b₂]
  · simp [crossMap_apply, DrawnDiagram.sum_corner, firstFaceProj, firstFaceHomotopy, a₁, a₂, a₃,
      a₅, b₃, K.square_top.2.1]
    have h := K.complete (v .ac)
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  · simp [crossMap_apply, firstFaceProj, firstFaceHomotopy, b₅, K.acC_G]

variable (hρ : ∀ u, ρ (K.acA (K.G u)) = u) (hρ' : ∀ w, K.acA (K.G (ρ w)) = w)

include hρ hρ' in
/-- **The face at `c` contracts to its small part**, when the turn is invertible. -/
theorem proj_eq_last {d : (∀ x, S x) →ₗ[R] ∀ x, S x}
    (hd : ∀ a, toWhole (R := R) (M := fun _ : Unit => S) () (d a) =
      K.total (toWhole (R := R) (M := fun _ : Unit => S) () a))
    (v : ∀ x, S x) {y : BraidCorner} (hy : y.mask 2 = 1) :
    crossMap (lastFaceProj K ρ) v y =
      v y + d (crossMap (lastFaceHomotopy K ρ) v) y +
        crossMap (lastFaceHomotopy K ρ) (d v) y := by
  have h₁ := hd v
  have h₂ := hd (crossMap (lastFaceHomotopy K ρ) v)
  simp only [toWhole, BraidCube.total, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk.injEq, crossMap_apply, DrawnDiagram.sum_corner, lastFaceHomotopy, LinearMap.zero_apply,
    zero_add, add_zero, map_zero] at h₁ h₂
  obtain ⟨a₁, ⟨-, a₃, a₄⟩, ⟨-, -, a₇⟩, -⟩ := h₁
  obtain ⟨b₁, ⟨-, b₃, b₄⟩, ⟨-, -, b₇⟩, -⟩ := h₂
  revert hy
  cases y <;> intro hy <;> try (exact absurd hy (by decide))
  · simp [crossMap_apply, DrawnDiagram.sum_corner, lastFaceProj, lastFaceHomotopy, a₁, a₃, a₄,
      a₇, b₁, BraidCube.topPart, sub_eq_add_neg]
  · simp [crossMap_apply, DrawnDiagram.sum_corner, lastFaceProj, lastFaceHomotopy, a₁, a₃, a₄,
      a₇, b₃]
    have e := congrArg (fun t => K.G (ρ t)) (K.acA_eq (v .ac))
    simp only [map_sub, hρ, sub_eq_iff_eq_add] at e
    have h := K.complete (v .ac)
    simp only [← K.square_top.2.1] at h
    rw [← sub_eq_zero, ← neg_eq_zero, ← h, e]
    abel
  · simp [crossMap_apply, DrawnDiagram.sum_corner, lastFaceProj, lastFaceHomotopy, b₄]
    abel
  · simp [crossMap_apply, lastFaceProj, lastFaceHomotopy, b₇, hρ']

variable {K}
  {L : BraidCube R (S' .abc) (S' .ab) (S' .ac) (S' .bc) (S' .a) (S' .b) (S' .c) (S' .none)}
  {z : ℤ}

/-- **From the face at `c` to that at `a`.**  Through the small parts the map is `z` times that of
the matching when it is so on the kernel at the top and on the pair. -/
theorem last_to_first (m : BraidCube.Match K L) {e : ∀ x y, S x →ₗ[R] S' y}
    (hh : ∀ x y, x.height ≠ y.height → e x y = 0)
    (htop : ∀ t, L.topPart (e .abc .abc (K.topPart t)) = z • m.top t)
    (hpair : ∀ r, e .bc .ab r - e .ac .ab (K.G (ρ (K.bcB r))) +
      L.abcC (L.H (e .bc .ac r - e .ac .ac (K.G (ρ (K.bcB r))))) = z • m.bc r)
    (v : ∀ x, S x) {y : BraidCorner} (hy : y.mask 0 = 1) :
    crossMap (firstFaceProj L) (crossMap e (crossMap (lastFaceProj K ρ) v)) y =
      z • crossMap (matchEntry m) v y := by
  have hz : ∀ t t' t'', e .abc .ab t = 0 ∧ e .abc .ac t = 0 ∧ e .abc .bc t = 0 ∧
      e .ac .abc t' = 0 ∧ e .bc .abc t'' = 0 := fun t t' t'' => by
    simp [hh .abc .ab (by decide), hh .abc .ac (by decide), hh .abc .bc (by decide),
      hh .ac .abc (by decide), hh .bc .abc (by decide)]
  set r := v .bc + K.abcA (K.H (v .ac)) with hr
  have hp := hpair r
  have hq := congrArg (fun t => L.G (L.abB t)) hp
  simp only [map_add, map_sub, map_zsmul, smul_add, hr] at hp hq
  revert hy
  cases y <;> intro hy <;> try (exact absurd hy (by decide))
  all_goals simp [crossMap_apply, DrawnDiagram.sum_corner, firstFaceProj, lastFaceProj, matchEntry,
    crossEntry, fun t => (hz t 0 0).1,
    fun t => (hz t 0 0).2.1, fun t => (hz t 0 0).2.2.1, fun t => (hz 0 t 0).2.2.2.1,
    fun t => (hz 0 0 t).2.2.2.2]
  · exact htop (v .abc)
  · rw [← sub_eq_zero] at hp ⊢
    rw [← hp]
    abel
  · rw [← neg_inj, ← sub_eq_zero]
    rw [← sub_eq_zero] at hq
    rw [← hq]
    abel

variable (ρ' : S' .c →ₗ[R] S' .a)

/-- **From the face at `a` to that at `c`**, to the corrected map of the matching. -/
theorem first_to_last (m : BraidCube.Match K L) (hρ₁ : ∀ u, ρ' (L.acA (L.G u)) = u)
    {e : ∀ x y, S x →ₗ[R] S' y} (hh : ∀ x y, x.height ≠ y.height → e x y = 0)
    (htop : ∀ t, L.topPart (e .abc .abc (K.topPart t)) = z • m.top t)
    (hpair : ∀ p, e .ab .bc p - e .ac .bc (K.G (K.abB p)) +
      L.abcA (L.H (e .ab .ac p - e .ac .ac (K.G (K.abB p)))) = z • m.ab p)
    (v : ∀ x, S x) {y : BraidCorner} (hy : y.mask 2 = 1) :
    crossMap (lastFaceProj L ρ') (crossMap e (crossMap (firstFaceProj K) v)) y =
      z • crossMap (correctedEntry m ρ') v y := by
  have hz : ∀ t t' t'', e .abc .ab t = 0 ∧ e .abc .ac t = 0 ∧ e .abc .bc t = 0 ∧
      e .ac .abc t' = 0 ∧ e .ab .abc t'' = 0 := fun t t' t'' => by
    simp [hh .abc .ab (by decide), hh .abc .ac (by decide), hh .abc .bc (by decide),
      hh .ac .abc (by decide), hh .ab .abc (by decide)]
  set p := v .ab + K.abcC (K.H (v .ac)) with hp₀
  have hp := hpair p
  have hq := congrArg (fun t => L.G (ρ' (L.bcB t))) hp
  have hturn : ρ' (m.b (K.bcC (K.abcA (K.H (v .ac))))) =
      L.abB (m.bc (K.abcA (K.H (v .ac)))) := by
    rw [← m.bc_step.1, hρ₁]
  simp only [map_add, map_sub, map_zsmul, smul_add, hp₀, m.ab_step.1, K.square_top.1, hturn] at hp hq
  revert hy
  cases y <;> intro hy <;> try (exact absurd hy (by decide))
  all_goals simp [crossMap_apply, DrawnDiagram.sum_corner, firstFaceProj, lastFaceProj, matchEntry,
    correctedEntry, crossEntry, fun t => (hz t 0 0).1,
    fun t => (hz t 0 0).2.1, fun t => (hz t 0 0).2.2.1, fun t => (hz 0 t 0).2.2.2.1,
    fun t => (hz 0 0 t).2.2.2.2]
  · exact htop (v .abc)
  · rw [← neg_inj, ← sub_eq_zero]
    rw [← sub_eq_zero] at hq
    rw [← hq]
    abel
  · rw [← sub_eq_zero] at hp ⊢
    rw [← hp]
    abel

end Entries

section Families

variable {k R : Type} [CommRing k] [CommRing R] {O : Type} {M M' : O → BraidCorner → Type}
  [∀ o l, AddCommGroup (M o l)] [∀ o l, Module R (M o l)] [∀ o l, Module k (M o l)]
  [∀ o l, AddCommGroup (M' o l)] [∀ o l, Module R (M' o l)] [∀ o l, Module k (M' o l)]
  {F : StateFamily k R M} {F' : StateFamily k R M'}
  {step : ∀ o o' l, M o l →ₗ[R] M o' l} {step' : ∀ o o' l, M' o l →ₗ[R] M' o' l}
  {K : ∀ o, BraidCube.Over R M o} {i j : Fin 3}

omit [∀ o l, Module k (M' o l)] in
/-- The differential of a natural cube does not come onto a face from outside. -/
theorem isFaceMap_diff (hK : BraidCube.IsNatural F step K) (o : O) :
    IsFaceMap i i (F.diff o) := by
  intro a ha y hy
  have h := hK.diff_eq o a
  simp only [toWhole, BraidCube.total, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Prod.mk.injEq] at h
  obtain ⟨h₁, ⟨h₂, h₃, h₄⟩, ⟨h₅, h₆, h₇⟩, -⟩ := h
  have h₀ : a .abc = 0 := ha .abc (by fin_cases i <;> rfl)
  revert hy ha
  fin_cases i <;> cases y <;> intro ha hy <;> try (exact absurd hy (by decide))
  all_goals first
    | exact h₁
    | simp [h₂, h₃, h₄, h₀]
    | simp [h₅, ha .ab rfl, ha .ac rfl]
    | simp [h₆, ha .ab rfl, ha .bc rfl]
    | simp [h₇, ha .ac rfl, ha .bc rfl]

/-- The coordinates on a face are natural. -/
theorem isNaturalMap_faceEntry (hK : BraidCube.IsNatural F step K) :
    StateFamily.IsNaturalMap F F 0 fun o => crossMap (faceEntry (R := R) (M o) i) := by
  refine isNaturalMap_crossMap hK.step_apply hK.step_apply fun x y => ?_
  by_cases h : x = y ∧ y.mask i = 1
  · obtain ⟨rfl, h⟩ := h
    refine .inr ⟨(add_zero _).symm, fun o n v hv => ?_, fun o o' v => ?_⟩
    · simpa [faceEntry, h] using hv
    · simp [faceEntry, h]
  · exact .inl fun o => dif_neg h

/-- The maps of the small faces are natural. -/
theorem isNaturalMap_proj (hK : BraidCube.IsNatural F step K) {ρ : ∀ o, M o .c →ₗ[R] M o .a}
    (hρ : IsNaturalPart F F step step ρ)
    (hB : IsNaturalPart F F step step fun o => (K o).abcB)
    (hbB : IsNaturalPart F F step step fun o => (K o).bcB) :
    StateFamily.IsNaturalMap F F 0 (fun o => crossMap (firstFaceProj (K o))) ∧
      StateFamily.IsNaturalMap F F (-1) (fun o => crossMap (firstFaceHomotopy (K o))) ∧
      StateFamily.IsNaturalMap F F 0 (fun o => crossMap (lastFaceProj (K o) (ρ o))) ∧
      StateFamily.IsNaturalMap F F (-1) fun o => crossMap (lastFaceHomotopy (K o) (ρ o)) := by
  obtain ⟨⟨kA, kC, kB, -⟩, kG, kH⟩ := hK.steps, hK.split
  have top : IsNaturalPart F F step step fun o => (K o).topPart :=
    ⟨fun o n v hv => sub_mem hv ((kH.comp hB).1 o n v hv), fun o o' v => by
      simp [BraidCube.topPart, (kH.comp hB).2 o o' v]⟩
  have one : ∀ l, IsNaturalPart F F step step fun o => (LinearMap.id : M o l →ₗ[R] M o l) :=
    fun l => ⟨fun _ _ _ h => h, fun _ _ _ => rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine isNaturalMap_crossMap hK.step_apply hK.step_apply fun x y => ?_
    <;> cases x <;> cases y <;>
    first
    | exact .inl fun _ => rfl
    | exact .inr ⟨by simp only [hK.deg_eq]; rfl, by
        first
        | exact top
        | exact one _
        | exact kC.comp kH
        | exact kA.comp kH
        | exact isNaturalPart_neg (kG.comp kB)
        | exact isNaturalPart_neg (kG.comp (kB.comp (kC.comp kH)))
        | exact isNaturalPart_neg (kG.comp (hρ.comp hbB))
        | exact isNaturalPart_neg (kG.comp (hρ.comp (hbB.comp (kA.comp kH))))
        | exact kH
        | exact kG
        | exact isNaturalPart_neg (kG.comp hρ)⟩

/-- **Maps of faces through their small parts.**  A chain map of faces that is `z` times `g` after
the projections is `z` times `g` up to a homotopy on the faces. -/
theorem exists_faceHomotopy {L : ∀ o, BraidCube.Over R M' o}
    (hL : BraidCube.IsNatural F' step' L)
    {u g : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l}
    {P h : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M o l} {P' h' : ∀ o, (∀ l, M' o l) →ₗ[R] ∀ l, M' o l}
    (hu : StateFamily.IsNaturalMap F F' 0 u) (hh : StateFamily.IsNaturalMap F F (-1) h)
    (hP' : StateFamily.IsNaturalMap F' F' 0 P') (hh' : StateFamily.IsNaturalMap F' F' (-1) h')
    (fu : ∀ o, IsFaceMap i j (u o)) (fh : ∀ o, IsFaceMap i i (h o))
    (fP' : ∀ o, IsFaceMap j j (P' o)) (fh' : ∀ o, IsFaceMap j j (h' o))
    (eP : ∀ o a y, y.mask i = 1 → P o a y = a y + F.diff o (h o a) y + h o (F.diff o a) y)
    (eP' : ∀ o a y, y.mask j = 1 →
      P' o a y = a y + F'.diff o (h' o a) y + h' o (F'.diff o a) y)
    (chain : ∀ o a y, y.mask j = 1 → u o (F.diff o a) y = F'.diff o (u o a) y)
    {z : ℤ} (hz : ∀ o a y, y.mask j = 1 → P' o (u o (P o a)) y = z • g o a y) :
    ∃ κ : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l, StateFamily.IsNaturalMap F F' (-1) κ ∧
      (∀ o, IsFaceMap i j (κ o)) ∧ (∀ o a y, y.mask j ≠ 1 → κ o a y = 0) ∧
      ∀ o a y, y.mask j = 1 →
        u o a y = z • g o a y + (F'.diff o (κ o a) y + κ o (F.diff o a) y) := by
  let A : ∀ o, (∀ l, M o l) →ₗ[R] ∀ l, M' o l := fun o =>
    -(P' o ∘ₗ (u o ∘ₗ h o) + h' o ∘ₗ u o)
  have hA : StateFamily.IsNaturalMap F F' (-1) A :=
    (((hh.comp hu (add_zero _)).comp hP' (add_zero _)).add (hu.comp hh' (zero_add _))).neg
  refine ⟨fun o => crossMap (faceEntry (R := R) (M' o) j) ∘ₗ A o,
    hA.comp (isNaturalMap_faceEntry hL) (add_zero _), fun o a ha y hy => ?_,
    fun o a y hy => by simp [crossMap_faceEntry, hy], fun o a y hy => ?_⟩
  · have e₁ : ∀ x, x.mask j = 1 → u o (h o a) x = 0 := fun x hx => fu o _ (fh o a ha) x hx
    simp [crossMap_faceEntry, hy, A, fP' o _ e₁ y hy, fh' o _ (fu o a ha) y hy]
  · have sq : F'.diff o (F'.diff o (u o (h o a))) = 0 :=
      (toWhole (R := R) o).injective (by rw [hL.diff_eq, hL.diff_eq, total_total, map_zero])
    have hd : ∀ (b c : ∀ l, M' o l), (∀ x, x.mask j = 1 → b x = c x) →
        F'.diff o b y = F'.diff o c y := fun b c hbc => (isFaceMap_diff hL o).congr hbc hy
    set w := u o (h o a) with hw
    -- the projection commutes with the differential on the face
    have hPd : P' o (F'.diff o w) y = F'.diff o (P' o w) y := by
      rw [eP' o _ y hy, hd (P' o w) _ (fun x hx => eP' o w x hx), sq]
      simp only [map_zero, Pi.zero_apply, add_zero]
      show _ = F'.diff o (w + F'.diff o (h' o w) + h' o (F'.diff o w)) y
      have sq' : F'.diff o (F'.diff o (h' o w)) = 0 :=
        (toWhole (R := R) o).injective (by rw [hL.diff_eq, hL.diff_eq, total_total, map_zero])
      simp [map_add, sq']
    have hPu : P' o (u o (P o a)) y = P' o (u o a) y + F'.diff o (P' o w) y +
        P' o (u o (h o (F.diff o a))) y := by
      rw [← hPd]
      have e : ∀ x, x.mask j = 1 → u o (P o a) x =
          (u o a + F'.diff o w + u o (h o (F.diff o a))) x := fun x hx => by
        rw [(fu o).congr (fun x' hx' => eP o a x' hx') hx]
        show u o (a + F.diff o (h o a) + h o (F.diff o a)) x = _
        simp [hw, chain o (h o a) x hx]
      simp [(fP' o).congr e hy]
    have hu' : P' o (u o a) y =
        u o a y + F'.diff o (h' o (u o a)) y + h' o (u o (F.diff o a)) y := by
      rw [eP' o _ y hy,
        (fh' o).congr (fun x hx => (chain o a x hx).symm) hy]
    rw [hu', hz o a y hy] at hPu
    have e₁ : F'.diff o (crossMap (faceEntry (R := R) (M' o) j) (A o a)) y =
        F'.diff o (A o a) y := hd _ _ fun x hx => by simp [crossMap_faceEntry, hx]
    simp only [LinearMap.comp_apply, e₁, crossMap_faceEntry, if_pos hy]
    simp only [A, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply, Pi.neg_apply,
      Pi.add_apply, map_neg, map_add, ← hw, hPu]
    abel

/-- The components of a natural map of degree zero keep the heights and are natural. -/
theorem entry_of_isNaturalMap (hK : BraidCube.IsNatural F step K)
    {L : ∀ o, BraidCube.Over R M' o} (hL : BraidCube.IsNatural F' step' L)
    {e : ∀ o x y, M o x →ₗ[R] M' o y}
    (he : StateFamily.IsNaturalMap F F' 0 fun o => crossMap (e o)) (x y : BraidCorner) :
    (x.height ≠ y.height → ∀ o, e o x y = 0) ∧
      IsNaturalPart F F' step step' fun o => e o x y := by
  refine ⟨fun hne o => LinearMap.ext fun v => ?_, fun o n v hv => ?_, fun o o' v => ?_⟩
  · have h := ((he.1 o) x y v).1 (by rw [hK.deg_eq, hL.deg_eq, add_zero]; exact Ne.symm hne)
    rwa [crossMap_single] at h
  · have h := ((he.1 o) x y v).2 n hv
    rwa [crossMap_single] at h
  · have h := congrFun (he.2 o o' (Pi.single x v)) y
    have hs : F.step o o' (Pi.single x v) = Pi.single x (step o o' x v) := funext fun t => by
      rw [hK.step_apply]
      by_cases ht : t = x
      · subst ht
        simp
      · simp [Pi.single_eq_of_ne ht]
    rwa [hs, crossMap_single, hL.step_apply, crossMap_single] at h

end Families

end FurtherProofs.LasagnaBraid

end
