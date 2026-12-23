/-
The kernel of a map off a closed set is spanned by tori.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Suspension
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Tracks

/-!
# The kernel is spanned by tori

Let `f` be an isomorphism on homology with coefficients in a system of rank one on the target, and
one to one off a closed part `J` of the target with a tube `φ`.  The part of the source over `J`
is a space `S` with a tube `t` that has the same normal coordinate in the plane.  Then every class
off `J` that dies is swept out by the circles about `S`.  In degree one such a class vanishes, if
the pieces of `S` correspond to those of `J`, and in higher degrees the tori over cycles that span
the homology of `S` span the kernel.

## Main results

* `HandleCalculus.Gompf.injective_pushPair_zero`: homology in degree zero.
* `HandleCalculus.Gompf.eq_zero_of_pushSubset_eq_zero`: the kernel in degree one vanishes.
* `HandleCalculus.Gompf.mem_iSup_range_of_pushSubset_eq_zero`: the kernel is spanned by tori.
-/

open Canon Canon.EdgeTwist Set Function Topology Finsupp
open Published2.Links.LocalCoefficients (edgeTwist_ext)

noncomputable section

namespace HandleCalculus.Gompf

section Zero

variable {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y] {R : Type} [CommRing R]

/-- The points at the ends of a path are multiples of each other up to a boundary. -/
theorem exists_boundary_eq_smul_sub (θ : EdgeTwist S R) {x y : S} (h : Joined x y) :
    ∃ (w : TwistedChains S R 1) (v : Rˣ), θ.boundary 0 w =
      (v : R) • single (ContinuousMap.const _ y) 1 - single (ContinuousMap.const _ x) 1 := by
  let K : C(unitInterval × Unit, S) := ⟨fun q => h.somePath q.1, by fun_prop⟩
  refine ⟨θ.prism K 0 (single (ContinuousMap.const _ ()) 1),
    θ.val (trackSimplex K ()), ?_⟩
  rw [θ.boundary_prism_zero, pushEnd, linearCombination_single, one_smul, pushTwisted_single]
  congr 3
  · ext
    simp [K]
  · ext
    simp [K]

variable (θ : EdgeTwist Y R) (K : C(unitInterval × Y, Y))

/-- At the end of a homotopy that makes the ends of each path equal, boundaries of paths vanish. -/
theorem pushEnd_boundary_zero (h0 : K.curry 0 = ContinuousMap.id Y)
    (h1 : ∀ y y', Joined y y' → K (1, y) = K (1, y')) (w : TwistedChains Y R 1) :
    θ.pushEnd K 0 (θ.boundary 0 w) = 0 := by
  have h2 : θ.comap (K.curry 0) = θ := by
    rw [h0]
    exact edgeTwist_ext fun _ => rfl
  have h := boundary_pushEnd θ K w
  rw [h2] at h
  rw [← h]
  clear h
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ a =>
    have h3 : (K.curry 1).comp σ = ContinuousMap.const _ (K (1, σ (simplexVertex 0))) :=
      ContinuousMap.ext fun t => h1 _ _ (joinedIn_univ.1
        ((isPathConnected_univ.image σ.continuous).joinedIn _ ⟨t, trivial, rfl⟩ _
          ⟨simplexVertex 0, trivial, rfl⟩ |>.mono (subset_univ _)))
    rw [pushEnd, linearCombination_single, h3, smul_smul, map_smul, θ.boundary_const,
      if_pos Even.zero, smul_zero]

/-- **Homology in degree zero.**  A map is one to one in degree zero, if two points can be joined as
soon as their images move to the same point under a homotopy that makes the ends of each path
equal. -/
theorem injective_pushPair_zero (g : C(S, Y)) (h0 : K.curry 0 = ContinuousMap.id Y)
    (h1 : ∀ y y', Joined y y' → K (1, y) = K (1, y'))
    (hS : ∀ s s', K (1, g s) = K (1, g s') → Joined s s') {A' B' : Set Y} {B : Set S}
    (hA : MapsTo g univ A') (hB : MapsTo g B B') (hB' : B' = ∅) :
    Injective (pushPair θ g hA hB 0) := by
  obtain hemp | hne := isEmpty_or_nonempty S
  · refine (injective_iff_map_eq_zero _).2 fun x _ => ?_
    obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective x
    have h : c = 0 := Finsupp.ext fun σ => hemp.elim (σ (simplexVertex 0))
    subst h
    exact map_zero _
  let cls : TwistedChains S R 0 →ₗ[R] (θ.comap g).PairHomology univ B 0 :=
    relClass (θ.comap g).boundary (twistedWithin R univ) (twistedWithin R B) 0 ∘ₗ
      LinearMap.codRestrict _ LinearMap.id
        (fun c => twistedWithin_univ (R := R).ge (Submodule.mem_top (x := c)))
  let β : Y → S := invFun fun s => K (1, g s)
  let L : TwistedChains Y R 0 →ₗ[R] (θ.comap g).PairHomology univ B 0 :=
    linearCombination R fun σ =>
      (((θ.val (trackSimplex K (g (β (σ (simplexVertex 0))))))⁻¹ : Rˣ) : R) •
        cls (single (ContinuousMap.const _ (β (σ (simplexVertex 0)))) 1)
  have key : ∀ c, cls c = L (θ.pushEnd K 0 (pushTwisted R g 0 c)) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single σ a =>
      obtain ⟨s, rfl⟩ : ∃ s, σ = ContinuousMap.const _ s := ⟨_, eq_const_vertex σ⟩
      have h : K (1, g (β (K (1, g s)))) = K (1, g s) :=
        invFun_eq (f := fun s => K (1, g s)) ⟨s, rfl⟩
      obtain ⟨w, v, hw⟩ := exists_boundary_eq_smul_sub (θ.comap g) (hS _ _ h.symm)
      have h3 : ∀ t b, θ.pushEnd K 0 (pushTwisted R g 0 (single (ContinuousMap.const _ t) b)) =
          (b * θ.val (trackSimplex K (g t))) • single (ContinuousMap.const _ (K (1, g t))) 1 :=
        fun t b => by
          rw [pushTwisted_single, pushEnd, linearCombination_single, smul_smul]
          rfl
      have h4 : cls (single (ContinuousMap.const _ s) 1) =
          (v : R) • cls (single (ContinuousMap.const _ (β (K (1, g s)))) 1) := by
        rw [← map_smul, eq_comm, ← sub_eq_zero, ← map_sub, ← hw]
        refine relClass_eq_zero.2
          ⟨w, twistedWithin_univ (R := R).ge (Submodule.mem_top (x := w)), ?_⟩
        change (θ.comap g).boundary 0 w - (θ.comap g).boundary 0 w ∈ _
        rw [sub_self]
        exact zero_mem _
      have h2 := pushEnd_boundary_zero θ K h0 h1 (pushTwisted R g 1 w)
      rw [← θ.boundary_pushTwisted, hw, map_sub, map_smul, map_sub, map_smul, h3, h3,
        h, smul_smul, ← sub_smul, one_mul, one_mul] at h2
      have h5 := DFunLike.congr_fun h2 (ContinuousMap.const _ (K (1, g s)))
      rw [Finsupp.smul_apply, single_eq_same, smul_eq_mul, mul_one, Finsupp.zero_apply,
        sub_eq_zero] at h5
      rw [h3, map_smul, linearCombination_single, one_smul, smul_smul, ← h5]
      change _ = (a * (v * _) * _) • cls (single (ContinuousMap.const _ (β (K (1, g s)))) 1)
      rw [← mul_assoc, mul_assoc (a * _), ContinuousMap.const_apply, Units.mul_inv, mul_one,
        ← smul_single_one, map_smul, h4, smul_smul]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective x
  obtain ⟨w, -, h⟩ := relClass_eq_zero.1 hx
  change pushTwisted R g 0 c - θ.boundary 0 w ∈ twistedWithin R B' 0 at h
  rw [hB', twistedWithin_empty, Submodule.mem_bot, sub_eq_zero] at h
  refine (key c).trans ?_
  rw [h, pushEnd_boundary_zero θ K h0 h1, map_zero]

end Zero

section Plane

variable {S J : Type} [TopologicalSpace S] [TopologicalSpace J] {R : Type} [CommRing R]

/-- A map over the plane is one to one on the homology in degree two modulo the part off the axis,
if points whose images lie in the same piece can be joined, and all pieces contract. -/
theorem injective_pushPair_offAxis (θ : EdgeTwist ((J × ℝ) × ℝ) R)
    (g : C((S × ℝ) × ℝ, (J × ℝ) × ℝ)) {r : (S × ℝ) × ℝ → ℝ} (hr : ∀ q, 0 < r q)
    (hg1 : ∀ q, (g q).1.2 = r q * q.1.2) (hg2 : ∀ q, (g q).2 = r q * q.2)
    (c : C(unitInterval × J, J)) (hc0 : ∀ j, c (0, j) = j)
    (hc1 : ∀ j j', Joined j j' → c (1, j) = c (1, j'))
    (hS : ∀ s s', c (1, (g ((s, 1), 1)).1.1) = c (1, (g ((s', 1), 1)).1.1) → Joined s s')
    (hB : MapsTo g (offAxis S) (offAxis J)) :
    Injective (pushPair θ g (mapsTo_univ g univ) hB 2) := by
  have hJ : IsOpen (offSlice (∅ : Set J)) := isOpen_offSlice isOpen_empty
  have hoff : ∀ z : (S × ℝ) × ℝ, z.1 ∈ offSlice (∅ : Set S) → (g z).1 ∈ offSlice (∅ : Set J) :=
    fun z hz => .inl (hg1 z ▸ mul_ne_zero (hr z).ne' (hz.resolve_right id))
  refine injective_pushPair_offSlice θ g (isOpen_offSlice isOpen_empty) (isOpen_belowSlice hJ)
    (isOpen_aboveSlice hJ) belowSlice_union_aboveSlice (mapsTo_univ g univ) hB
    (fun z hz => hz.imp (fun h => hg2 z ▸ mul_neg_of_pos_of_neg (hr z) h) (hoff z))
    (fun z hz => hz.imp (fun h => hg2 z ▸ mul_pos (hr z) h) (hoff z)) ?_
  refine injective_pushPair_offSlice θ (g.comp (unitSlice (S × ℝ))) isOpen_empty
    (L := {q | q.1.2 < 0}) (H := {q | 0 < q.1.2}) (isOpen_lt (by fun_prop) continuous_const)
    (isOpen_lt continuous_const (by fun_prop)) ?_ _ _
    (fun z hz => (hg1 (z, 1)).trans_lt (mul_neg_of_pos_of_neg (hr _) (hz.resolve_right id)))
    (fun z hz => (mul_pos (hr _) (hz.resolve_right id)).trans_eq (hg1 (z, 1)).symm) ?_
  · ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : q.1 ∈ offSlice (∅ : Set J) := .inl (ne_iff_lt_or_gt.2 h)
      exact ⟨.inr h', .inr h'⟩
    · have h' : q.1 ∈ offSlice (∅ : Set J) := by
        obtain ⟨h1 | h1, h2 | h2⟩ := h
        exacts [absurd h1 (not_lt.2 h2.le), h2, h1, h1]
      exact (h'.resolve_right id).lt_or_gt
  · let K : C(unitInterval × ((J × ℝ) × ℝ), (J × ℝ) × ℝ) :=
      ⟨fun q => ((c (q.1, q.2.1.1), (1 - (q.1 : ℝ)) * q.2.1.2 + q.1),
        (1 - (q.1 : ℝ)) * q.2.2 + q.1), by fun_prop⟩
    refine injective_pushPair_zero θ K _ ?_ (fun y y' h => ?_) (fun s s' h => hS s s' ?_) _ _ ?_
    · ext q
      · exact hc0 _
      · simp [K]
      · simp [K]
    · simp [K, hc1 _ _ (h.map (f := fun q : (J × ℝ) × ℝ => q.1.1) (by fun_prop))]
    · exact congrArg (fun q : (J × ℝ) × ℝ => q.1.1) h
    · exact eq_empty_of_forall_notMem fun q h =>
        lt_asymm (show q.1.2 < 0 from h.1) (show 0 < q.1.2 from h.2)

/-- The homology of a space is that of the space modulo the empty set. -/
theorem relInclusion_empty_surjective (ζ : EdgeTwist S R) (k : ℕ) :
    Surjective (relInclusion (d := ζ.boundary) (T := twistedWithin R univ)
      (S₂ := twistedWithin R (∅ : Set S)) (fun _ => le_rfl) (fun _ => bot_le) k) := fun b => by
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective b
  obtain _ | k := k
  · exact ⟨relClass _ _ _ 0 ⟨z, hz⟩, rfl⟩
  · exact ⟨relClass _ _ _ (k + 1)
      ⟨z, hz.1, (twistedWithin_empty (R := R) (X := S) (k := k)).le hz.2⟩, rfl⟩

/-- If maps to `S` span its homology, their products with the plane span the homology modulo the
part off the axis, two degrees higher. -/
theorem iSup_range_pushPair_offAxis {ι : Type*} {A : ι → Type} [∀ j, TopologicalSpace (A j)]
    (θ : EdgeTwist ((S × ℝ) × ℝ) R) (g : ∀ j, C(A j, S)) {k : ℕ}
    (h : ⨆ j, LinearMap.range
      (((θ.comap (unitSlice (S × ℝ))).comap (unitSlice S)).pushHomology (g j) k) = ⊤) :
    ⨆ j, LinearMap.range (pushPair θ (prodLine (prodLine (g j))) (mapsTo_univ _ univ)
      (B := offAxis (A j)) (B' := offAxis S) (fun _ h => h) (k + 2)) = ⊤ := by
  refine iSup_range_pushPair_offSlice θ (isOpen_offSlice isOpen_empty) (fun j => prodLine (g j)) ?_
  refine iSup_range_pushPair_offSlice (θ.comap (unitSlice (S × ℝ))) isOpen_empty g ?_
  refine eq_top_iff.2 fun b hb => ?_
  obtain ⟨a, rfl⟩ := relInclusion_empty_surjective _ k b
  have ha : a ∈ ⨆ j, LinearMap.range
      (((θ.comap (unitSlice (S × ℝ))).comap (unitSlice S)).pushHomology (g j) k) :=
    h ▸ Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := relInclusion
    (d := ((θ.comap (unitSlice (S × ℝ))).comap (unitSlice S)).boundary) (T := twistedWithin R univ)
      (S₂ := twistedWithin R (∅ : Set S)) (fun _ => le_rfl) (fun _ => bot_le) k) ha
  rw [Submodule.map_iSup] at h2
  refine SetLike.le_def.1 (iSup_mono fun j => ?_) h2
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  refine ⟨relInclusion (fun _ => le_rfl) (fun _ => bot_le) k c, ?_⟩
  obtain ⟨c, rfl⟩ := relClass_surjective c
  rfl

end Plane

section Tubes

/-- The plane of the normal directions. -/
abbrev NormalPlane : Type := EuclideanSpace ℝ (Fin 2)

variable {S J X Y : Type} [TopologicalSpace S] [TopologicalSpace J] [TopologicalSpace X]
  [TopologicalSpace Y] {R : Type} [CommRing R]

/-- A tube in the coordinates of two lines. -/
def linesTube (t : C(S × NormalPlane, X)) : C((S × ℝ) × ℝ, X) :=
  t.comp (planeHomeomorph S)

variable (η : EdgeTwist Y R) {f : C(X, Y)} {W O : Set Y} {φ : C(J × NormalPlane, Y)}
  {t : C(S × NormalPlane, X)}

/-- The kernel over an open set comes from the homology of the product with the plane modulo the
part off the axis. -/
theorem exists_offAxis_class (hW : IsOpen W) (hO : IsOpen O) (hcov : W ∪ range φ ∪ O = univ)
    (he : IsHomeomorph (O.restrictPreimage f)) (hφ : IsOpenEmbedding φ) (ht : IsOpenEmbedding t)
    (hφW : ∀ q, φ q ∈ W ↔ q.2 ≠ 0) (hft : ∀ q, ∃ j, ∃ r > (0 : ℝ), φ (j, r • q.2) = f (t q))
    (htf : ∀ x j, f x = φ (j, 0) → x ∈ range t) (hT : ∀ k, Bijective (η.pushHomology f k)) {k : ℕ}
    {x : (η.comap f).Homology (f ⁻¹' W) k} (hx : pushSubset η f (mapsTo_preimage f W) k x = 0) :
    ∃ (hA : MapsTo (f.comp (linesTube t)) univ (range φ))
      (hB : MapsTo (f.comp (linesTube t)) (offAxis S) (W ∩ range φ))
      (hB' : MapsTo (linesTube t) (offAxis S) (f ⁻¹' W))
      (b : ((η.comap f).comap (linesTube t)).PairHomology univ (offAxis S) (k + 1)),
      pushPair η (f.comp (linesTube t)) hA hB (k + 1) b = 0 ∧
        pushSubset (η.comap f) (linesTube t) hB' k (pairBoundary _ univ (offAxis S) k b) = x := by
  have hftW : ∀ q, f (t q) ∈ W ↔ q.2 ≠ 0 := fun q => by
    obtain ⟨j, r, hr, hj⟩ := hft q
    rw [← hj, hφW, smul_ne_zero_iff_right hr.ne']
  have hA : MapsTo (f.comp (linesTube t)) univ (range φ) := fun q _ => by
    obtain ⟨j, r, -, hj⟩ := hft (planeHomeomorph S q)
    exact ⟨_, hj⟩
  have hB' : MapsTo (linesTube t) (offAxis S) (f ⁻¹' W) := fun q hq => (hftW _).2 (mem_offAxis.1 hq)
  have ht' : IsOpenEmbedding (linesTube t) := ht.comp (planeHomeomorph S).isOpenEmbedding
  have hBW : ∀ q, f (linesTube t q) ∈ W → q ∈ offAxis S := fun q hq => mem_offAxis.2 ((hftW _).1 hq)
  refine ⟨hA, fun q hq => ⟨hB' hq, hA trivial⟩, hB', exists_tube_class η f hW hφ.isOpen_range hO
    hcov he ht' hA _ _ hBW ?_ hT hx⟩
  rintro x ⟨⟨j, v⟩, hj⟩ hxW
  have hv : v = 0 := not_not.1 fun h => hxW (hj ▸ (hφW (j, v)).2 h)
  subst hv
  obtain ⟨q, rfl⟩ := htf x j hj.symm
  exact ⟨(planeHomeomorph S).symm q, congrArg t ((planeHomeomorph S).apply_symm_apply q)⟩

/-- A class of the tubes that dies vanishes in degree two, if each piece is connected. -/
theorem eq_zero_of_pushPair_eq_zero (hφ : IsOpenEmbedding φ) (hφW : ∀ q, φ q ∈ W ↔ q.2 ≠ 0)
    (c : C(unitInterval × J, J)) (hc0 : ∀ j, c (0, j) = j)
    (hc1 : ∀ j j', Joined j j' → c (1, j) = c (1, j')) {F : C((S × ℝ) × ℝ, Y)}
    {g : C((S × ℝ) × ℝ, (J × ℝ) × ℝ)} (hF : F = (linesTube φ).comp g) {r : (S × ℝ) × ℝ → ℝ}
    (hr : ∀ q, 0 < r q) (hg1 : ∀ q, (g q).1.2 = r q * q.1.2) (hg2 : ∀ q, (g q).2 = r q * q.2)
    (hS : ∀ s s', c (1, (g ((s, 1), 1)).1.1) = c (1, (g ((s', 1), 1)).1.1) → Joined s s')
    (hA : MapsTo F univ (range φ)) (hB : MapsTo F (offAxis S) (W ∩ range φ))
    {b : (η.comap F).PairHomology univ (offAxis S) 2} (hb : pushPair η F hA hB 2 b = 0) :
    b = 0 := by
  subst hF
  have hφ' : IsOpenEmbedding (linesTube φ) := hφ.comp (planeHomeomorph J).isOpenEmbedding
  have hg : MapsTo g (offAxis S) (offAxis J) := fun q hq =>
    hq.imp (fun h => hg2 q ▸ mul_ne_zero (hr q).ne' h)
      fun h => .inl (hg1 q ▸ mul_ne_zero (hr q).ne' (h.resolve_right id))
  have hφr : range (linesTube φ) = range φ := (planeHomeomorph J).surjective.range_comp φ
  refine (injective_iff_map_eq_zero _).1 (injective_pushPair_offAxis (η.comap (linesTube φ)) g
    hr hg1 hg2 c hc0 hc1 hS hg) b ?_
  have hBW : MapsTo (linesTube φ) (offAxis J) (W ∩ range φ) :=
    fun q hq => ⟨(hφW _).2 (mem_offAxis.1 hq), hφr ▸ mem_range_self q⟩
  refine (pushPair_bijective_of_homeomorph η (linesTube φ) ((Homeomorph.Set.univ _).trans
    (hφ'.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hφr))) (fun _ => rfl)
    (fun q _ => hφr ▸ mem_range_self q) hBW (fun q _ h => mem_offAxis.2 ((hφW _).1 h.1)) 2).1 ?_
  rw [map_zero, ← hb]
  obtain ⟨b, rfl⟩ := relClass_surjective b
  exact congrArg (relClass _ _ _ 2) (Subtype.ext (pushTwisted_comp (linesTube φ) g b.1).symm)

/-- **The kernel in degree one vanishes.** -/
theorem eq_zero_of_pushSubset_eq_zero (hW : IsOpen W) (hO : IsOpen O)
    (hcov : W ∪ range φ ∪ O = univ) (he : IsHomeomorph (O.restrictPreimage f))
    (hφ : IsOpenEmbedding φ) (ht : IsOpenEmbedding t) (hφW : ∀ q, φ q ∈ W ↔ q.2 ≠ 0)
    (hft : ∀ q, ∃ j, ∃ r > (0 : ℝ), φ (j, r • q.2) = f (t q))
    (htf : ∀ x j, f x = φ (j, 0) → x ∈ range t)
    (hT : ∀ k, Bijective (η.pushHomology f k)) (c : C(unitInterval × J, J))
    (hc0 : ∀ j, c (0, j) = j) (hc1 : ∀ j j', Joined j j' → c (1, j) = c (1, j'))
    (hS : ∀ q q' p p', φ p = f (t q) → φ p' = f (t q') → c (1, p.1) = c (1, p'.1) →
      Joined q.1 q'.1) {x : (η.comap f).Homology (f ⁻¹' W) 1}
    (hx : pushSubset η f (mapsTo_preimage f W) 1 x = 0) : x = 0 := by
  obtain ⟨hA, hB, hB', b, hb, rfl⟩ :=
    exists_offAxis_class η hW hO hcov he hφ ht hφW hft htf hT hx
  choose j r hr hj using hft
  have hφ' : IsOpenEmbedding (linesTube φ) := hφ.comp (planeHomeomorph J).isOpenEmbedding
  let G (q : (S × ℝ) × ℝ) : (J × ℝ) × ℝ :=
    ((j (planeHomeomorph S q), r (planeHomeomorph S q) * q.1.2), r (planeHomeomorph S q) * q.2)
  have hG : ∀ q, linesTube φ (G q) = f (linesTube t q) := fun q => by
    have h : planeHomeomorph J (G q) =
        (j (planeHomeomorph S q), r (planeHomeomorph S q) • (planeHomeomorph S q).2) := by
      refine Prod.ext rfl (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [G, planeHomeomorph]
    exact (congrArg φ h).trans (hj _)
  let g : C((S × ℝ) × ℝ, (J × ℝ) × ℝ) := ⟨G, hφ'.isInducing.continuous_iff.2
    ((f.comp (linesTube t)).continuous.congr fun q => (hG q).symm)⟩
  have hb0 : b = 0 := eq_zero_of_pushPair_eq_zero η hφ hφW c hc0 hc1 (g := g)
    (ContinuousMap.ext fun q => (hG q).symm) (fun q => hr (planeHomeomorph S q)) (fun _ => rfl)
    (fun _ => rfl) (fun s s' h => hS _ _ _ _ (hj _) (hj _) h) hA hB hb
  rw [hb0, map_zero, map_zero]

/-- The tube over a map to the core. -/
def tubeOver {A : Type} [TopologicalSpace A] (t : C(S × NormalPlane, X)) (g : C(A, S)) :
    C(A × NormalPlane, X) :=
  t.comp (g.prodMap (ContinuousMap.id NormalPlane))

/-- **The kernel in degree two is spanned by tori.** -/
theorem mem_iSup_range_of_pushSubset_eq_zero (hW : IsOpen W) (hO : IsOpen O)
    (hcov : W ∪ range φ ∪ O = univ) (he : IsHomeomorph (O.restrictPreimage f))
    (hφ : IsOpenEmbedding φ) (ht : IsOpenEmbedding t) (hφW : ∀ q, φ q ∈ W ↔ q.2 ≠ 0)
    (hft : ∀ q, ∃ j, ∃ r > (0 : ℝ), φ (j, r • q.2) = f (t q))
    (htf : ∀ x j, f x = φ (j, 0) → x ∈ range t)
    (hT : ∀ k, Bijective (η.pushHomology f k)) {ι : Type*} {A : ι → Type}
    [∀ j, TopologicalSpace (A j)] (g : ∀ j, C(A j, S)) {k : ℕ}
    (hg : ⨆ j, LinearMap.range (((((η.comap f).comap (linesTube t)).comap (unitSlice (S × ℝ))).comap
      (unitSlice S)).pushHomology (g j) k) = ⊤)
    (hgW : ∀ j, MapsTo (tubeOver t (g j)) {q | q.2 ≠ 0} (f ⁻¹' W))
    {x : (η.comap f).Homology (f ⁻¹' W) (k + 1)}
    (hx : pushSubset η f (mapsTo_preimage f W) (k + 1) x = 0) :
    x ∈ ⨆ j, LinearMap.range (pushSubset (η.comap f) (tubeOver t (g j)) (hgW j) (k + 1)) := by
  obtain ⟨hA, hB, hB', b, hb, rfl⟩ :=
    exists_offAxis_class η hW hO hcov he hφ ht hφW hft htf hT hx
  have h1 : b ∈ ⨆ j, LinearMap.range (pushPair ((η.comap f).comap (linesTube t))
      (prodLine (prodLine (g j))) (mapsTo_univ _ univ) (B := offAxis (A j)) (B' := offAxis S)
      (fun _ h => h) (k + 2)) :=
    iSup_range_pushPair_offAxis ((η.comap f).comap (linesTube t)) g hg ▸ Submodule.mem_top
  have h2 := Submodule.mem_map_of_mem (f := pushSubset (η.comap f) (linesTube t) hB' (k + 1) ∘ₗ
    pairBoundary _ univ (offAxis S) (k + 1)) h1
  rw [Submodule.map_iSup] at h2
  refine SetLike.le_def.1 (iSup_mono fun j => ?_) h2
  rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
  let P : C((A j × ℝ) × ℝ, A j × NormalPlane) := planeHomeomorph (A j)
  have hP : MapsTo P (offAxis (A j)) {q | q.2 ≠ 0} := fun q => mem_offAxis.1
  refine ⟨pushSubset ((η.comap f).comap (tubeOver t (g j))) P hP (k + 1)
    (pairBoundary _ univ (offAxis (A j)) (k + 1) c), ?_⟩
  obtain ⟨c, rfl⟩ := relClass_surjective c
  refine congrArg (relClass _ _ _ (k + 1)) (Subtype.ext ?_)
  refine (pushTwisted_comp (tubeOver t (g j)) P _).symm.trans (Eq.trans ?_
    (congrArg (pushTwisted R (linesTube t) (k + 1))
      (((η.comap f).comap (linesTube t)).boundary_pushTwisted (prodLine (prodLine (g j))) c.1)))
  exact pushTwisted_comp (linesTube t) (prodLine (prodLine (g j))) _

end Tubes

end HandleCalculus.Gompf
