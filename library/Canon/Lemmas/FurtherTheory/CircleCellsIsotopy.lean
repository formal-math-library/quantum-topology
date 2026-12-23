/-
The isotopies of the plane behind the associator and the unitors of the circle.
-/
import Canon.Lemmas.Bordism.CircleWitnesses
import Canon.Lemmas.FurtherTheory.AxisIsotopy

/-!
# The isotopies behind the associator and the unitors of the circle

The surfaces of the associator and of the unitors are drawn in the plane: a pair of pants as in its
model, the surfaces glued into its legs as in theirs, made smaller, and the cylinders as round
rings.  An isotopy of the plane which commutes with complex conjugation moves the holes along the
real axis and carries the picture of one side to the picture of the other.  Its end is a
diffeomorphism of the surfaces which respects the collars and commutes with their reflections.

## Main results

* `FurtherTheory.AxisIsotopy.exists_associator`: the isotopy which regroups three legs.
* `FurtherTheory.AxisIsotopy.exists_leftUnitor`, `FurtherTheory.AxisIsotopy.exists_rightUnitor`:
  the isotopies which centre the leg that is left when a disc fills the other.
* `FurtherTheory.AxisIsotopy.isAssociatorClass`, `FurtherTheory.AxisIsotopy.isLeftUnitorClass`,
  `FurtherTheory.AxisIsotopy.isRightUnitorClass`: the mapping cylinders of their ends are classes
  which commute with the reflections.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold ComplexConjugate
open BordismB PlanarDomain Manifold

noncomputable section

namespace FurtherTheory.AxisIsotopy

/-- Two properties agree if the first implies the second, something has the first and only one
thing has the second. -/
theorem iff_of_unique {T : Type*} {R S : T → Prop} (h : ∀ b, R b → S b) (hR : ∃ b, R b)
    (hS : ∀ a b, S a → S b → a = b) (a : T) : R a ↔ S a :=
  ⟨h a, fun ha => let ⟨b, hb⟩ := hR; hS b a (h b hb) ha ▸ hb⟩

/-! ### Rings -/

/-- The circle after the empty manifold, as one circle about the origin. -/
theorem isCircleSystem_emptySum :
    IsCircleSystem ((ClosedOrientedManifold.empty 1).sum circle) (fun _ => 0)
      (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) 1 := by
  have h := (IsCircleSystem.empty (r := 1) one_pos (fun y => isEmptyElim y)
    fun y => isEmptyElim y).sum isCircleSystem_id fun y => isEmptyElim y
  refine (congrArg₂ (fun p q => IsCircleSystem ((ClosedOrientedManifold.empty 1).sum circle)
    p q 1) ?_ ?_).mpr h <;>
  · funext y
    rcases y with y | y
    · exact isEmptyElim y
    · rfl

/-- The circle before the empty manifold, as one circle about the origin. -/
theorem isCircleSystem_sumEmpty :
    IsCircleSystem (circle.sum (ClosedOrientedManifold.empty 1)) (fun _ => 0)
      (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) 1 := by
  have h := isCircleSystem_id.sum (IsCircleSystem.empty (r := 1) one_pos
    (fun y => isEmptyElim y) fun y => isEmptyElim y) fun _ y => isEmptyElim y
  refine (congrArg₂ (fun p q => IsCircleSystem (circle.sum (ClosedOrientedManifold.empty 1))
    p q 1) ?_ ?_).mpr h <;>
  · funext y
    rcases y with y | y
    · rfl
    · exact isEmptyElim y

/-- The places of the three small holes of a picture in which the last two are close. -/
def holes : Fin 3 → ℝ := ![-1 / 4, 11 / 48, 13 / 48]

/-- The three holes are far apart. -/
theorem le_norm_holes_sub (i j : Fin 3) (hij : i ≠ j) :
    3 * (1 / 144) ≤ ‖(holes i : ℂ) - holes j‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [holes]

/-- Three circles, grouped to the right, about the three holes. -/
theorem isCircleSystem_right :
    IsCircleSystem (circle.sum (circle.sum circle))
      (Sum.elim (fun _ => (holes 0 : ℂ)) (Sum.elim (fun _ => (holes 1 : ℂ)) fun _ => (holes 2 : ℂ)))
      (Sum.elim id (Sum.elim id id)) (1 / 144) := by
  have hc : ∀ x : ℝ, IsCircleSystem circle (fun _ => (x : ℂ)) id (1 / 144) :=
    fun x => IsCircleSystem.circle (Complex.conj_ofReal x) (by norm_num)
  refine (hc _).sum ((hc _).sum (hc _) fun _ _ => le_norm_holes_sub 1 2 (by decide)) ?_
  rintro _ (_ | _)
  · exact le_norm_holes_sub 0 1 (by decide)
  · exact le_norm_holes_sub 0 2 (by decide)

/-- Three circles, grouped to the left, about the three holes. -/
theorem isCircleSystem_left :
    IsCircleSystem ((circle.sum circle).sum circle)
      (Sum.elim (Sum.elim (fun _ => (holes 0 : ℂ)) fun _ => (holes 1 : ℂ)) fun _ => (holes 2 : ℂ))
      (Sum.elim (Sum.elim id id) id) (1 / 144) := by
  have hc : ∀ x : ℝ, IsCircleSystem circle (fun _ => (x : ℂ)) id (1 / 144) :=
    fun x => IsCircleSystem.circle (Complex.conj_ofReal x) (by norm_num)
  refine ((hc _).sum (hc _) fun _ _ => le_norm_holes_sub 0 1 (by decide)).sum (hc _) ?_
  rintro (_ | _) _
  · exact le_norm_holes_sub 0 2 (by decide)
  · exact le_norm_holes_sub 1 2 (by decide)

/-- A cylinder which is drawn as rings with real centres has a reflection, which preserves its
product structure. -/
theorem exists_reflection_rings {M N : ClosedOrientedManifold 1} {P : BordismB M N}
    {f : M.carrier → N.carrier}
    {c : (Icc (0 : ℝ) 1 × M.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ P.carrier}
    (hP : IsProduct P f c) {cen : M.carrier → ℂ} {dir : M.carrier → Circle} {r : ℝ}
    (hS : IsCircleSystem M cen dir r) {ι : P.carrier → ℂ} {g : ℝ → ℝ}
    (hval : ∀ (u : Icc (0 : ℝ) 1) x, ι (c (u, x)) = cen x + (g u : ℂ) * dir x) :
    ∃ τ : P.carrier → P.carrier, IsFibrewise τ ∧ ∀ w, ι (τ w) = conj (ι w) := by
  obtain ⟨ρ, hρ⟩ := hS.exists_reflection
  obtain ⟨hρc, hρi⟩ := hS.continuous_involutive_reflection hρ
  refine ⟨fun w => c ((c.symm w).1, ρ (c.symm w).2), ⟨f, c, ρ, hP, hρc, hρi,
    hS.dense_reflection_ne hρ, fun u x => by simp⟩, fun w => ?_⟩
  obtain ⟨⟨u, x⟩, rfl⟩ : ∃ p, c p = w := c.surjective w
  simp only [Diffeomorph.symm_apply_apply]
  rw [hval, hval, (hρ x).1, (hρ x).2, map_add, map_mul, hS.conj_cen, Complex.conj_ofReal,
    Circle.coe_inv_eq_conj]

/-! ### Pictures of glued surfaces -/

/-- A picture of a surface made of two pieces has a reflection if the pictures of the pieces have
reflections. -/
theorem exists_reflection_pieces {W₁ W₂ X : Type*} {i₁ : W₁ → X} {i₂ : W₂ → X}
    (hs : range i₁ ∪ range i₂ = univ) {p : X → ℂ} (hp : Injective p) {σ₁ : W₁ → W₁} {σ₂ : W₂ → W₂}
    (h₁ : ∀ w, p (i₁ (σ₁ w)) = conj (p (i₁ w))) (h₂ : ∀ w, p (i₂ (σ₂ w)) = conj (p (i₂ w))) :
    ∃ τ : X → X, (∀ x, p (τ x) = conj (p x)) ∧ (∀ w, τ (i₁ w) = i₁ (σ₁ w)) ∧
      ∀ w, τ (i₂ w) = i₂ (σ₂ w) := by
  have key : ∀ x, ∃ x', p x' = conj (p x) := fun x => by
    rcases hs.ge (mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨_, h₁ w⟩
    · exact ⟨_, h₂ w⟩
  choose τ hτ using key
  exact ⟨τ, hτ, fun w => hp ((hτ _).trans (h₁ w).symm), fun w => hp ((hτ _).trans (h₂ w).symm)⟩

/-- The reflection of the two surfaces drawn in the legs of a pair of pants. -/
theorem reflection_legs {W₁ W₂ : Type*} {p : W₁ ⊕ W₂ → ℂ} {κ₁ : W₁ → ℂ} {κ₂ : W₂ → ℂ}
    {σ₁ : W₁ → W₁} {σ₂ : W₂ → W₂} (h₁ : ∀ w, κ₁ (σ₁ w) = conj (κ₁ w))
    (h₂ : ∀ w, κ₂ (σ₂ w) = conj (κ₂ w)) (e₁ : ∀ w, p (Sum.inl w) = -1 / 4 + κ₁ w / 12)
    (e₂ : ∀ w, p (Sum.inr w) = 1 / 4 + κ₂ w / 12) (w : W₁ ⊕ W₂) :
    p (Sum.map σ₁ σ₂ w) = conj (p w) := by
  rcases w with w | w
  · simp [e₁, h₁, Complex.conj_ofNat]
  · simp [e₂, h₂, Complex.conj_ofNat]

/-- An isotopy of the plane along the real axis which is a similarity near the holes carries one
axial model to another by a diffeomorphism with a mapping cylinder. -/
theorem exists_isMappingCylinder {M : ClosedOrientedManifold 1} {W W' : BordismB M circle}
    {ι : W.carrier → ℂ} {ι' : W'.carrier → ℂ} {κ : Type*} [Fintype κ] {cen cen' : κ → ℝ}
    {dir : M.carrier → Circle} {n : M.carrier → κ} {r r' a d k : ℝ}
    (h : IsAxialModel W ι (fun y => cen (n y)) dir r)
    (h' : IsAxialModel W' ι' (fun y => cen' (n y)) dir r') (hr : 0 < r) (ha : r < a) (hd : a < d)
    (hk : 0 < k) (hk1 : k ≤ 1) (hr' : k * r = r')
    (hsep : ∀ i j, i ≠ j → 2 * d ≤ cen i - cen j ∧ 2 * d ≤ cen' i - cen' j ∨
      2 * d ≤ cen j - cen i ∧ 2 * d ≤ cen' j - cen' i)
    (hin : ∀ i, |cen i| + d ≤ 1 / 2 ∧ |cen' i| + d ≤ 1 / 2) :
    ∃ (Φ Ψ : ℝ × ℂ → ℂ) (b : TwoBordism.Class W W') (ψ : W.carrier → W'.carrier),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧ (∀ z, Φ (0, z) = z) ∧
      (∀ s z, Φ (s, conj z) = conj (Φ (s, z))) ∧ b.IsMappingCylinder ψ ∧
      ∀ x, ι' (ψ x) = Φ (1, ι x) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, hc, hfix, hdisc⟩ :=
    exists_isotopy cen cen' (hr.le.trans ha.le) hd hk hk1 hsep hin
  obtain ⟨F, hF, hFΦ⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy hΦ hΨ hinv h0
  obtain ⟨b, ψ, hb, hψ⟩ := h.exists_isMappingCylinder h' hr ha hk hr' hF
    (fun z hz => (hFΦ z).trans (hfix 1 z hz)) fun y z hz => by
      rw [hFΦ, hdisc _ z hz, Complex.real_smul]
  exact ⟨Φ, Ψ, b, ψ, hΦ, hΨ, hinv, h0, hc, hb, fun x => (hψ x).trans (hFΦ _)⟩

/-- A diffeomorphism which is, in two pictures, a map of the plane commuting with complex
conjugation commutes with the reflections. -/
theorem isEquivariant {M N : ClosedOrientedManifold 1} {X Z : BordismB M N}
    {a : TwoBordism.Class X Z} {ψ : X.carrier → Z.carrier} (ha : a.IsMappingCylinder ψ)
    {p : X.carrier → ℂ} {q : Z.carrier → ℂ} (hq : Injective q) {G : ℂ → ℂ}
    (hG : ∀ z, G (conj z) = conj (G z)) (hψ : ∀ x, q (ψ x) = G (p x))
    {τ : X.carrier → X.carrier} {τ' : Z.carrier → Z.carrier} (hτ : ∀ x, p (τ x) = conj (p x))
    (hτ' : ∀ x, q (τ' x) = conj (q x)) : a.IsEquivariant τ τ' :=
  ⟨ψ, ha, fun x => hq (by rw [hψ, hτ, hG, hτ', hψ])⟩

section Cells

variable {V : BordismB (circle.sum circle) circle} {ιV : V.carrier → ℂ}
  {D : BordismB (ClosedOrientedManifold.empty 1) circle} {ιD : D.carrier → ℂ}
  {C : BordismB circle circle}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ C.carrier}
  {σ : V.carrier → V.carrier} {δ : D.carrier → D.carrier}

/-! ### The associator -/

section Associator

variable {A : BordismB ((circle.sum circle).sum circle) (circle.sum (circle.sum circle))}
  {ca : (Icc (0 : ℝ) 1 × ((circle.sum circle).sum circle).carrier)
    ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ A.carrier}
  {X : BordismB ((circle.sum circle).sum circle) circle} {i₁ : (V.sum C).carrier → X.carrier}
  {i₂ : V.carrier → X.carrier} {Y : BordismB (circle.sum (circle.sum circle)) circle}
  {k₁ : (C.sum V).carrier → Y.carrier} {k₂ : V.carrier → Y.carrier}
  {Z : BordismB ((circle.sum circle).sum circle) circle} {l₁ : A.carrier → Z.carrier}
  {l₂ : Y.carrier → Z.carrier}

/-- **The isotopy of the associator**: the three legs of two pairs of pants, glued into one
another, are moved along the real axis from one grouping to the other. -/
theorem exists_associator (hV : IsStandardPants V ιV) (hC : IsProduct C id c)
    (hA : IsProduct A (Equiv.sumAssoc circle.carrier circle.carrier circle.carrier) ca)
    (hX : IsGluing (V.sum C) V X i₁ i₂) (hY : IsGluing (C.sum V) V Y k₁ k₂)
    (hZ : IsGluing A Y Z l₁ l₂) :
    ∃ (ιC : C.carrier → ℂ) (p : X.carrier → ℂ) (q : Z.carrier → ℂ),
      (∃ g : ℝ → ℝ, ∀ (u : Icc (0 : ℝ) 1) (x : Circle), ιC (c (u, x)) = g u * x) ∧
      X.IsPlanarEmbedding p ∧ ((∀ w, p (i₁ (Sum.inl w)) = -1 / 4 + ιV w / 12) ∧
        (∀ w, p (i₁ (Sum.inr w)) = 1 / 4 + ιC w / 12) ∧ ∀ v, p (i₂ v) = ιV v) ∧
      Z.IsPlanarEmbedding q ∧ ((∀ w, q (l₂ (k₁ (Sum.inl w))) = -1 / 4 + ιC w / 12) ∧
        (∀ w, q (l₂ (k₁ (Sum.inr w))) = 1 / 4 + ιV w / 12) ∧ ∀ v, q (l₂ (k₂ v)) = ιV v) ∧
      (∃ g : ℝ → ℝ, ∀ (u : Icc (0 : ℝ) 1) x, q (l₁ (ca (u, x))) =
        Sum.elim (Sum.elim (fun _ => (holes 0 : ℂ)) fun _ => (holes 1 : ℂ))
          (fun _ => (holes 2 : ℂ)) x + (g u : ℂ) * (Sum.elim (Sum.elim id id) id x : Circle)) ∧
      ∃ (Φ Ψ : ℝ × ℂ → ℂ) (b : TwoBordism.Class X Z) (ψ : X.carrier → Z.carrier),
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
        (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧ (∀ z, Φ (0, z) = z) ∧
        (∀ s z, Φ (s, conj z) = conj (Φ (s, z))) ∧ b.IsMappingCylinder ψ ∧
        ∀ x, q (ψ x) = Φ (1, p x) := by
  have hVo : ∀ p : EuclideanHalfSpace 1 × Circle, halfLineCoord p.1 ≤ 1 / 2 →
      ιV (V.outCollar p) = polar 0 1 (-halfLineCoord p.1, p.2) :=
    fun p _ => hV.outCollar_eq_polar p
  obtain ⟨ιC, gC, hC', hCv, hCo⟩ :=
    hC.exists_isAxialModel isCircleSystem_id surjective_id (ρ₀ := 1 / 12) (by norm_num)
        (by norm_num)
  obtain ⟨ιX, hX', hX₁, hX₂, hX₃⟩ := hX.exists_isAxialModel_legs hV hV.isAxialModel hC' hVo hCo
  obtain ⟨ιY, hY', hY₁, hY₂, hY₃⟩ := hY.exists_isAxialModel_legs hV hC' hV.isAxialModel hCo hVo
  let n : ((circle.sum circle).sum circle).carrier → Fin 3 :=
    Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 2
  rw [show (1 / 12 / 12 : ℝ) = 1 / 144 by norm_num] at hX' hY'
  have hY'' : IsAxialModel Y ιY
      (Sum.elim (fun _ => (holes 0 : ℂ)) (Sum.elim (fun _ => (holes 1 : ℂ)) fun _ => (holes 2 : ℂ)))
      (Sum.elim id (Sum.elim id id)) (1 / 144) := by
    refine (congrArg (fun p => IsAxialModel Y ιY p _ (1 / 144)) (funext fun y => ?_)).mpr hY'
    rcases y with y | y | y
    · change ((-1 / 4 : ℝ) : ℂ) = -1 / 4 + 0 / 12
      norm_num
    · change ((11 / 48 : ℝ) : ℂ) = 1 / 4 + -1 / 4 / 12
      norm_num
    · change ((13 / 48 : ℝ) : ℂ) = 1 / 4 + 1 / 4 / 12
      norm_num
  have hcen : Sum.elim (fun _ => (holes 0 : ℂ))
      (Sum.elim (fun _ => (holes 1 : ℂ)) fun _ => (holes 2 : ℂ)) ∘
        Equiv.sumAssoc circle.carrier circle.carrier circle.carrier =
      Sum.elim (Sum.elim (fun _ => (holes 0 : ℂ)) fun _ => (holes 1 : ℂ))
        fun _ => (holes 2 : ℂ) := by
    funext y
    rcases y with (y | y) | y <;> rfl
  have hdir : Sum.elim id (Sum.elim id id) ∘
      Equiv.sumAssoc circle.carrier circle.carrier circle.carrier =
        Sum.elim (Sum.elim id id) id := by
    funext y
    rcases y with (y | y) | y <;> rfl
  obtain ⟨ιZ, gA, hZ', hZr, -, -, -, hZv⟩ := hZ.exists_isAxialModel_prepend hA
    (Equiv.surjective _) hY'' isCircleSystem_right (hcen ▸ hdir ▸ isCircleSystem_left)
    (ρ₀ := 1 / 6) (by norm_num) le_rfl
  have hX'' : IsAxialModel X ιX (fun y => ((![-13 / 48, -11 / 48, 1 / 4] : Fin 3 → ℝ) (n y) : ℂ))
      (Sum.elim (Sum.elim id id) id) (1 / 144) := by
    refine (congrArg (fun p => IsAxialModel X ιX p _ (1 / 144)) (funext fun y => ?_)).mpr hX'
    rcases y with (y | y) | y
    · change ((-13 / 48 : ℝ) : ℂ) = -1 / 4 + -1 / 4 / 12
      norm_num
    · change ((-11 / 48 : ℝ) : ℂ) = -1 / 4 + 1 / 4 / 12
      norm_num
    · change ((1 / 4 : ℝ) : ℂ) = 1 / 4 + 0 / 12
      norm_num
  have hZ'' : IsAxialModel Z ιZ (fun y => (holes (n y) : ℂ)) (Sum.elim (Sum.elim id id) id)
      (1 / 144 * (1 / 6)) := by
    refine (congrArg₂ (fun p q => IsAxialModel Z ιZ p q (1 / 144 * (1 / 6))) ?_ ?_).mpr hZ' <;>
    · funext y
      rcases y with (y | y) | y <;> rfl
  refine ⟨ιC, ιX, ιZ, ⟨gC, hCv⟩, hX'.isPlanarEmbedding, ⟨hX₁, hX₂, hX₃⟩, hZ'.isPlanarEmbedding,
    ⟨fun w => (hZr _).trans (hY₁ w), fun w => (hZr _).trans (hY₂ w),
      fun v => (hZr _).trans (hY₃ v)⟩,
    ⟨gA, fun u x => (hZv u x).trans (congrArg₂ (fun a b => a + (gA u : ℂ) * b)
      (congrFun hcen x) (congrArg Subtype.val (congrFun hdir x)))⟩,
    exists_isMappingCylinder hX'' hZ'' (a := 1 / 96) (d := 1 / 64) (k := 1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [holes]
  · intro i
    fin_cases i <;> norm_num [holes, abs_of_pos, abs_of_neg]

/-- **The end of an isotopy along the real axis gives an associator class.** -/
theorem isAssociatorClass (hσ : ∀ w, ιV (σ w) = conj (ιV w)) (hC : IsProduct C id c)
    (hA : IsProduct A (Equiv.sumAssoc circle.carrier circle.carrier circle.carrier) ca)
    (hX : IsGluing (V.sum C) V X i₁ i₂) (hY : IsGluing (C.sum V) V Y k₁ k₂)
    (hZ : IsGluing A Y Z l₁ l₂) {ιC : C.carrier → ℂ} {p : X.carrier → ℂ} {q : Z.carrier → ℂ}
    {g gA : ℝ → ℝ} (hg : ∀ (u : Icc (0 : ℝ) 1) (x : Circle), ιC (c (u, x)) = g u * x)
    (hp : Injective p) (p₁ : ∀ w, p (i₁ (Sum.inl w)) = -1 / 4 + ιV w / 12)
    (p₂ : ∀ w, p (i₁ (Sum.inr w)) = 1 / 4 + ιC w / 12) (p₃ : ∀ v, p (i₂ v) = ιV v)
    (hq : Injective q) (q₁ : ∀ w, q (l₂ (k₁ (Sum.inl w))) = -1 / 4 + ιC w / 12)
    (q₂ : ∀ w, q (l₂ (k₁ (Sum.inr w))) = 1 / 4 + ιV w / 12) (q₃ : ∀ v, q (l₂ (k₂ v)) = ιV v)
    (hgA : ∀ (u : Icc (0 : ℝ) 1) x, q (l₁ (ca (u, x))) =
      Sum.elim (Sum.elim (fun _ => (holes 0 : ℂ)) fun _ => (holes 1 : ℂ))
        (fun _ => (holes 2 : ℂ)) x + (gA u : ℂ) * (Sum.elim (Sum.elim id id) id x : Circle))
    {G : ℂ → ℂ} (hG : ∀ z, G (conj z) = conj (G z)) {a : TwoBordism.Class X Z}
    {ψ : X.carrier → Z.carrier} (ha : a.IsMappingCylinder ψ) (hψ : ∀ x, q (ψ x) = G (p x)) :
    a.IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂ Sum.inl Sum.inr := by
  obtain ⟨τC, hfC, hτC⟩ := exists_reflection_rings hC isCircleSystem_id (ι := ιC) (g := g)
    fun u x => (hg u x).trans (zero_add _).symm
  obtain ⟨τA, hfA, hτA⟩ := exists_reflection_rings hA isCircleSystem_left (ι := q ∘ l₁) hgA
  obtain ⟨τX, hτX, x₁, x₂⟩ := exists_reflection_pieces hX.range_union hp
    (reflection_legs (p := p ∘ i₁) hσ hτC p₁ p₂) (σ₂ := σ) fun w => by rw [p₃, p₃, hσ]
  obtain ⟨τY, hτY, y₁, y₂⟩ := exists_reflection_pieces hY.range_union (hq.comp hZ.injective_right)
    (reflection_legs (p := q ∘ l₂ ∘ k₁) hτC hσ q₁ q₂) (σ₂ := σ) fun w =>
      (q₃ _).trans ((hσ w).trans (congrArg conj (q₃ w).symm))
  obtain ⟨τZ, hτZ, z₁, z₂⟩ := exists_reflection_pieces hZ.range_union hq hτA hτY
  exact ⟨τX, τZ, isEquivariant ha hq hG hψ hτX hτZ,
    ⟨Sum.map σ τC, σ, ⟨σ, τC, rfl, hfC, fun _ => rfl, fun _ => rfl⟩, rfl, x₁, x₂⟩,
    τA, τY, hfA, ⟨Sum.map τC σ, σ, ⟨τC, σ, hfC, rfl, fun _ => rfl, fun _ => rfl⟩, rfl, y₁, y₂⟩,
    z₁, z₂⟩

end Associator

/-! ### The unitors -/

section LeftUnitor

variable {L : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
  {cl : (Icc (0 : ℝ) 1 × ((ClosedOrientedManifold.empty 1).sum circle).carrier)
    ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ L.carrier}
  {X : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
  {i₁ : (D.sum C).carrier → X.carrier} {i₂ : V.carrier → X.carrier}

/-- **The isotopy of the left unitor**: when a disc fills the left leg of a pair of pants, the
other leg is moved to the centre. -/
theorem exists_leftUnitor (hV : IsStandardPants V ιV) (hD : IsStandardDisc D ιD)
    (hC : IsProduct C id c)
    (hL : IsProduct L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) cl)
    (hX : IsGluing (D.sum C) V X i₁ i₂) :
    ∃ (ιC : C.carrier → ℂ) (p : X.carrier → ℂ) (q : L.carrier → ℂ),
      (∃ g : ℝ → ℝ, ∀ (u : Icc (0 : ℝ) 1) (x : Circle), ιC (c (u, x)) = g u * x) ∧
      X.IsPlanarEmbedding p ∧ ((∀ w, p (i₁ (Sum.inl w)) = -1 / 4 + ιD w / 12) ∧
        (∀ w, p (i₁ (Sum.inr w)) = 1 / 4 + ιC w / 12) ∧ ∀ v, p (i₂ v) = ιV v) ∧
      L.IsPlanarEmbedding q ∧ (∃ g : ℝ → ℝ, ∀ (u : Icc (0 : ℝ) 1) x, q (cl (u, x)) =
        (g u : ℂ) * (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier Circle x : ℂ)) ∧
      ∃ (Φ Ψ : ℝ × ℂ → ℂ) (b : TwoBordism.Class X L) (ψ : X.carrier → L.carrier),
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
        (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧ (∀ z, Φ (0, z) = z) ∧
        (∀ s z, Φ (s, conj z) = conj (Φ (s, z))) ∧ b.IsMappingCylinder ψ ∧
        ∀ x, q (ψ x) = Φ (1, p x) := by
  obtain ⟨ιC, gC, hC', hCv, hCo⟩ :=
    hC.exists_isAxialModel isCircleSystem_id surjective_id (ρ₀ := 1 / 12) (by norm_num)
        (by norm_num)
  obtain ⟨ιX, hX', hX₁, hX₂, hX₃⟩ := hX.exists_isAxialModel_legs hV
    (hD.isAxialModel (fun y => isEmptyElim y) (fun y => isEmptyElim y) (1 / 12)) hC'
    (fun p _ => hD.outCollar_eq_polar p) hCo
  obtain ⟨ιL, gL, hL', hLv, -⟩ := hL.exists_isAxialModel isCircleSystem_emptySum
    (Equiv.surjective _) (ρ₀ := 1 / 144) (by norm_num) (by norm_num)
  have hX'' : IsAxialModel X ιX (fun _ => ((1 / 4 : ℝ) : ℂ))
      (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) (1 / 144) := by
    rw [show (1 / 144 : ℝ) = 1 / 12 / 12 by norm_num]
    refine (congrArg₂ (fun p q => IsAxialModel X ιX p q (1 / 12 / 12)) ?_ ?_).mpr hX' <;> funext y
    · rcases y with y | y
      · exact isEmptyElim y
      · simp
    · rcases y with y | y
      · exact isEmptyElim y
      · rfl
  exact ⟨ιC, ιX, ιL, ⟨gC, hCv⟩, hX'.isPlanarEmbedding, ⟨hX₁, hX₂, hX₃⟩, hL'.isPlanarEmbedding,
    ⟨gL, hLv⟩, exists_isMappingCylinder (n := fun _ => ()) (cen := fun _ : Unit => 1 / 4)
      (cen' := fun _ => 0) hX'' (by simpa using hL') (a := 1 / 96) (d := 1 / 64) (k := 1)
      (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl (by norm_num)
      (fun _ _ h => absurd rfl h) fun _ => by norm_num⟩

/-- **The end of an isotopy along the real axis gives a left unitor class.** -/
theorem isLeftUnitorClass (hσ : ∀ w, ιV (σ w) = conj (ιV w)) (hδ : ∀ w, ιD (δ w) = conj (ιD w))
    (hC : IsProduct C id c)
    (hL : IsProduct L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) cl)
    (hX : IsGluing (D.sum C) V X i₁ i₂) {ιC : C.carrier → ℂ} {p : X.carrier → ℂ}
    {q : L.carrier → ℂ} {g gL : ℝ → ℝ}
    (hg : ∀ (u : Icc (0 : ℝ) 1) (x : Circle), ιC (c (u, x)) = g u * x) (hp : Injective p)
    (p₁ : ∀ w, p (i₁ (Sum.inl w)) = -1 / 4 + ιD w / 12)
    (p₂ : ∀ w, p (i₁ (Sum.inr w)) = 1 / 4 + ιC w / 12) (p₃ : ∀ v, p (i₂ v) = ιV v)
    (hq : Injective q) (hgL : ∀ (u : Icc (0 : ℝ) 1) x, q (cl (u, x)) =
      (gL u : ℂ) * (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier Circle x : ℂ))
    {G : ℂ → ℂ} (hG : ∀ z, G (conj z) = conj (G z)) {a : TwoBordism.Class X L}
    {ψ : X.carrier → L.carrier} (ha : a.IsMappingCylinder ψ) (hψ : ∀ x, q (ψ x) = G (p x)) :
    a.IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr := by
  obtain ⟨τC, hfC, hτC⟩ := exists_reflection_rings hC isCircleSystem_id (ι := ιC) (g := g)
    fun u x => (hg u x).trans (zero_add _).symm
  obtain ⟨τL, hfL, hτL⟩ := exists_reflection_rings hL isCircleSystem_emptySum (ι := q) (g := gL)
    fun u x => (hgL u x).trans (zero_add _).symm
  obtain ⟨τX, hτX, x₁, x₂⟩ := exists_reflection_pieces hX.range_union hp
    (reflection_legs (p := p ∘ i₁) hδ hτC p₁ p₂) (σ₂ := σ) fun w => by rw [p₃, p₃, hσ]
  exact ⟨τX, τL, isEquivariant ha hq hG hψ hτX hτL,
    ⟨Sum.map δ τC, σ, ⟨δ, τC, rfl, hfC, fun _ => rfl, fun _ => rfl⟩, rfl, x₁, x₂⟩, hfL⟩

end LeftUnitor

section RightUnitor

variable {R : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
  {cr : (Icc (0 : ℝ) 1 × (circle.sum (ClosedOrientedManifold.empty 1)).carrier)
    ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ R.carrier}
  {X : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
  {i₁ : (C.sum D).carrier → X.carrier} {i₂ : V.carrier → X.carrier}

/-- **The isotopy of the right unitor**: when a disc fills the right leg of a pair of pants, the
other leg is moved to the centre. -/
theorem exists_rightUnitor (hV : IsStandardPants V ιV) (hD : IsStandardDisc D ιD)
    (hC : IsProduct C id c)
    (hR : IsProduct R (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) cr)
    (hX : IsGluing (C.sum D) V X i₁ i₂) :
    ∃ (ιC : C.carrier → ℂ) (p : X.carrier → ℂ) (q : R.carrier → ℂ),
      (∃ g : ℝ → ℝ, ∀ (u : Icc (0 : ℝ) 1) (x : Circle), ιC (c (u, x)) = g u * x) ∧
      X.IsPlanarEmbedding p ∧ ((∀ w, p (i₁ (Sum.inl w)) = -1 / 4 + ιC w / 12) ∧
        (∀ w, p (i₁ (Sum.inr w)) = 1 / 4 + ιD w / 12) ∧ ∀ v, p (i₂ v) = ιV v) ∧
      R.IsPlanarEmbedding q ∧ (∃ g : ℝ → ℝ, ∀ (u : Icc (0 : ℝ) 1) x, q (cr (u, x)) =
        (g u : ℂ) * (Equiv.sumEmpty Circle (ClosedOrientedManifold.empty 1).carrier x : ℂ)) ∧
      ∃ (Φ Ψ : ℝ × ℂ → ℂ) (b : TwoBordism.Class X R) (ψ : X.carrier → R.carrier),
        ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
        (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧ (∀ z, Φ (0, z) = z) ∧
        (∀ s z, Φ (s, conj z) = conj (Φ (s, z))) ∧ b.IsMappingCylinder ψ ∧
        ∀ x, q (ψ x) = Φ (1, p x) := by
  obtain ⟨ιC, gC, hC', hCv, hCo⟩ :=
    hC.exists_isAxialModel isCircleSystem_id surjective_id (ρ₀ := 1 / 12) (by norm_num)
        (by norm_num)
  obtain ⟨ιX, hX', hX₁, hX₂, hX₃⟩ := hX.exists_isAxialModel_legs hV hC'
    (hD.isAxialModel (fun y => isEmptyElim y) (fun y => isEmptyElim y) (1 / 12))
    hCo (fun p _ => hD.outCollar_eq_polar p)
  obtain ⟨ιR, gR, hR', hRv, -⟩ := hR.exists_isAxialModel isCircleSystem_sumEmpty
    (Equiv.surjective _) (ρ₀ := 1 / 144) (by norm_num) (by norm_num)
  have hX'' : IsAxialModel X ιX (fun _ => ((-1 / 4 : ℝ) : ℂ))
      (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) (1 / 144) := by
    rw [show (1 / 144 : ℝ) = 1 / 12 / 12 by norm_num]
    refine (congrArg₂ (fun p q => IsAxialModel X ιX p q (1 / 12 / 12)) ?_ ?_).mpr hX' <;> funext y
    · rcases y with y | y
      · simp
      · exact isEmptyElim y
    · rcases y with y | y
      · rfl
      · exact isEmptyElim y
  exact ⟨ιC, ιX, ιR, ⟨gC, hCv⟩, hX'.isPlanarEmbedding, ⟨hX₁, hX₂, hX₃⟩, hR'.isPlanarEmbedding,
    ⟨gR, hRv⟩, exists_isMappingCylinder (n := fun _ => ()) (cen := fun _ : Unit => -1 / 4)
      (cen' := fun _ => 0) hX'' (by simpa using hR') (a := 1 / 96) (d := 1 / 64) (k := 1)
      (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl (by norm_num)
      (fun _ _ h => absurd rfl h) fun _ => by norm_num⟩

/-- **The end of an isotopy along the real axis gives a right unitor class.** -/
theorem isRightUnitorClass (hσ : ∀ w, ιV (σ w) = conj (ιV w)) (hδ : ∀ w, ιD (δ w) = conj (ιD w))
    (hC : IsProduct C id c)
    (hR : IsProduct R (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) cr)
    (hX : IsGluing (C.sum D) V X i₁ i₂) {ιC : C.carrier → ℂ} {p : X.carrier → ℂ}
    {q : R.carrier → ℂ} {g gR : ℝ → ℝ}
    (hg : ∀ (u : Icc (0 : ℝ) 1) (x : Circle), ιC (c (u, x)) = g u * x) (hp : Injective p)
    (p₁ : ∀ w, p (i₁ (Sum.inl w)) = -1 / 4 + ιC w / 12)
    (p₂ : ∀ w, p (i₁ (Sum.inr w)) = 1 / 4 + ιD w / 12) (p₃ : ∀ v, p (i₂ v) = ιV v)
    (hq : Injective q) (hgR : ∀ (u : Icc (0 : ℝ) 1) x, q (cr (u, x)) =
      (gR u : ℂ) * (Equiv.sumEmpty Circle (ClosedOrientedManifold.empty 1).carrier x : ℂ))
    {G : ℂ → ℂ} (hG : ∀ z, G (conj z) = conj (G z)) {a : TwoBordism.Class X R}
    {ψ : X.carrier → R.carrier} (ha : a.IsMappingCylinder ψ) (hψ : ∀ x, q (ψ x) = G (p x)) :
    a.IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl := by
  obtain ⟨τC, hfC, hτC⟩ := exists_reflection_rings hC isCircleSystem_id (ι := ιC) (g := g)
    fun u x => (hg u x).trans (zero_add _).symm
  obtain ⟨τR, hfR, hτR⟩ := exists_reflection_rings hR isCircleSystem_sumEmpty (ι := q) (g := gR)
    fun u x => (hgR u x).trans (zero_add _).symm
  obtain ⟨τX, hτX, x₁, x₂⟩ := exists_reflection_pieces hX.range_union hp
    (reflection_legs (p := p ∘ i₁) hτC hδ p₁ p₂) (σ₂ := σ) fun w => by rw [p₃, p₃, hσ]
  exact ⟨τX, τR, isEquivariant ha hq hG hψ hτX hτR,
    ⟨Sum.map τC δ, σ, ⟨δ, τC, rfl, hfC, fun _ => rfl, fun _ => rfl⟩, rfl, x₁, x₂⟩, hfR⟩

end RightUnitor

end Cells

end FurtherTheory.AxisIsotopy
