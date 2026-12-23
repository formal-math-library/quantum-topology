import Canon.Lemmas.InfinityCat.CompactObjects.LastVertexSlice
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.LeftStraighten.ContractibleFibres

/-!
# Slices along left fibrations and trivial fibrations between them

A left fibration `π` induces left fibrations between fat slices, relative to the apex and relative
to a subdiagram, and trivial fibrations between the slices under a vertex and under its image.
Restriction of slices along a map of shapes that is orthogonal to the fat slices over all objects
is a trivial fibration; an example is the family of last vertices of a family of simplices.

These are the facts from which colimits of unions of shapes are glued (Lurie, *Higher topos
theory*, Propositions 2.1.2.1 and 4.2.3.10).

## Main results

* `SSet.trivialFibrations_of_comp`: two out of three for trivial fibrations.
* `InfinityCat.altSlice.leftFibrations_postcomp_apex`,
  `InfinityCat.altSlice.leftFibrations_postcomp_restrict`: relative postcomposition.
* `InfinityCat.altSlice.trivialFibrations_postcomp_vertex`: slices under a vertex.
* `InfinityCat.altSlice.trivialFibrations_restrict_of_isOrth`,
  `InfinityCat.altSlice.trivialFibrations_restrict_lastVertices`: restriction to last vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty InfinityCat

namespace SSet

/-- A left fibration `q` into the source of a trivial fibration `p` is a trivial fibration if its
composite with `p` is one. -/
theorem trivialFibrations_of_comp {X P Y : SSet.{u}} {q : X ⟶ P} {p : P ⟶ Y}
    (hq : leftFibrations q) (hp : trivialFibrations p) (hqp : trivialFibrations (q ≫ p)) :
    trivialFibrations q := by
  refine hq.rlp_monomorphisms_of_fibres fun t n u hu => ?_
  have : HasLiftingProperty ∂Δ[n].ι (q ≫ p) := hqp _ (monomorphisms.infer_property _)
  have sq : CommSq u ∂Δ[n].ι (q ≫ p) (const (p.app _ t)) := ⟨by
    rw [reassoc_of% hu, const_comp, comp_const]⟩
  -- move the filler over the fixed point to the fibre along a homotopy that fixes the boundary
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex)
    (const t) (sq.lift ≫ q) (const t)
    (by rw [comp_const, ← Category.assoc, sq.fac_left, hu])
    (by rw [comp_const, comp_const])
  let S := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionProd
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have := hp S.ι (monomorphisms.infer_property _)
  have hfp : f ≫ p = S.ι ≫ const (p.app _ t) := by
    ext d ⟨⟨x, s⟩, hy⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
    · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
      fin_cases j
      · refine (congrArg (p.app d) (hf₀ d _ rfl)).trans ?_
        exact congrArg (fun φ : Δ[n] ⟶ Y => φ.app d x)
          ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).trans sq.fac_right))
      · refine (congrArg (p.app d) (hf₁ d _ rfl)).trans ?_
        exact congrArg (fun φ : Δ[n] ⟶ Y => φ.app d x) (const_comp t p)
    · refine (congrArg (p.app d) (hfS d _ h)).trans ?_
      exact congrArg (fun φ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Y => φ.app d (⟨x, h⟩, s))
        (const_comp t p)
  have sq' : CommSq f S.ι p (const (p.app _ t)) := ⟨hfp⟩
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2) (x : (Δ[n] : SSet.{u}).obj d),
      (x, endSimplex d j) ∈ S.obj d := fun d j x =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨L, hL, hLA, -⟩ := hq.exists_homotopy_lift (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
    sq'.lift (fst _ _ ≫ u) sq.lift
    (by
      rw [Category.assoc, hu, comp_const]
      ext d ⟨x, s⟩
      have h := (congrArg (fun φ => φ.app d ⟨(x.1, s),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)⟩) sq'.fac_left).trans (hfS d _ x.2)
      exact h.symm)
    (by
      ext d x
      have h := (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hmem d 0 x⟩)
        sq'.fac_left).trans (hf₀ d _ rfl)
      exact h.symm)
    (by rw [sq.fac_left, ι₀_fst_assoc])
  refine ⟨ι₁ ≫ L, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hLA, ι₁_fst_assoc]
  · rw [Category.assoc, hL]
    ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hmem d 1 x⟩)
      sq'.fac_left).trans (hf₁ d _ rfl)

end SSet

namespace InfinityCat.altSlice

variable {K L C T : SSet.{u}} {π : T ⟶ C}

/-- The vertex of the image of a cocone is the image of its vertex. -/
theorem postcomp_forget (F : T ⟶ C) {p : K ⟶ T} {p' : K ⟶ C} (hp : p ≫ F = p') :
    postcomp F hp ≫ forget p' = forget p ≫ F := by
  ext n s
  exact yonedaEquiv_comp s.1.2 F

/-- Restriction of slices commutes with composition. -/
theorem restrict_postcomp (F : T ⟶ C) (i : L ⟶ K) (p : K ⟶ T) :
    restrict i p ≫ postcomp F (Category.assoc i p F) =
      postcomp F rfl ≫ restrict i (p ≫ F) := by
  ext n s
  exact altSlice.obj_ext (Category.assoc _ _ _) rfl

/-- A left fibration extends a cylinder with given ends from a left anodyne map of parameters and
a simplicial subset of the shape to the whole. -/
theorem exists_cylinder_lift (hπ : leftFibrations π) (R : K.Subcomplex) {A Z : SSet.{u}}
    (j : A ⟶ Z) (hj : leftAnodyne j) (H : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (a b : K ⊗ Z ⟶ T)
    (GA : (K ⊗ A) ⊗ Δ[1] ⟶ T) (GR : ((R : SSet.{u}) ⊗ Z) ⊗ Δ[1] ⟶ T)
    (ha : a ≫ π = ι₀ ≫ H) (hb : b ≫ π = ι₁ ≫ H)
    (hA₀ : ι₀ ≫ GA = K ◁ j ≫ a) (hA₁ : ι₁ ≫ GA = K ◁ j ≫ b)
    (hAH : GA ≫ π = (K ◁ j) ▷ _ ≫ H)
    (hR₀ : ι₀ ≫ GR = R.ι ▷ Z ≫ a) (hR₁ : ι₁ ≫ GR = R.ι ▷ Z ≫ b)
    (hRH : GR ≫ π = (R.ι ▷ Z) ▷ _ ≫ H)
    (hAR : (R.ι ▷ A) ▷ _ ≫ GA = ((R : SSet.{u}) ◁ j) ▷ _ ≫ GR) :
    ∃ G : (K ⊗ Z) ⊗ Δ[1] ⟶ T, ι₀ ≫ G = a ∧ ι₁ ≫ G = b ∧ (K ◁ j) ▷ _ ≫ G = GA ∧
      (R.ι ▷ Z) ▷ _ ≫ G = GR ∧ G ≫ π = H := by
  let P : (K ⊗ Z).Subcomplex := R.preimage (fst K Z)
  let toR : (P : SSet.{u}) ⟶ (R : SSet.{u}) ⊗ Z :=
    CartesianMonoidalCategory.lift (Subcomplex.lift (P.ι ≫ fst K Z) (by
      rintro d _ ⟨y, rfl⟩
      exact y.2)) (P.ι ≫ snd K Z)
  have htoR : toR ≫ R.ι ▷ Z = P.ι := rfl
  obtain ⟨f, hf₀, hf₁, hfP⟩ := exists_glueEnds P (toR ▷ Δ[1] ≫ GR) a b
    (by rw [ι₀_comp_assoc, hR₀, reassoc_of% htoR])
    (by rw [ι₁_comp_assoc, hR₁, reassoc_of% htoR])
  let E : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  let S : (K ⊗ Δ[1] : SSet.{u}).Subcomplex := R.unionProd E
  let toP : (S : SSet.{u}) ⊗ Z ⟶ (P.unionProd E : SSet.{u}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
      (fst _ _ ≫ S.ι ≫ fst _ _) (snd _ _)) (fst _ _ ≫ S.ι ≫ snd _ _)) (by
      rintro d _ ⟨⟨⟨y, hy⟩, z⟩, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        ((Subcomplex.mem_unionProd_iff _ _ _).1 hy))
  let sw : ∀ W : SSet.{u}, (K ⊗ Δ[1]) ⊗ W ⟶ (K ⊗ W) ⊗ Δ[1] := fun W =>
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _))
      (fst _ _ ≫ snd _ _)
  obtain ⟨G, hG, hGS, hGA⟩ := hπ.exists_lift_pushoutProduct S.ι j
    (leftAnodyne_pushoutObjObjι _ hj) (sw Z ≫ H) (toP ≫ f) (sw A ≫ GA)
    (by
      ext d ⟨⟨⟨k, s⟩, hy⟩, z⟩
      change π.app d (f.app d (⟨((k, z), s), _⟩)) = H.app d ((k, z), s)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases i
        · exact (congrArg (π.app d) (hf₀ d _ rfl)).trans
            (congrArg (fun φ : K ⊗ Z ⟶ C => φ.app d (k, z)) ha)
        · exact (congrArg (π.app d) (hf₁ d _ rfl)).trans
            (congrArg (fun φ : K ⊗ Z ⟶ C => φ.app d (k, z)) hb)
      · exact (congrArg (π.app d) (hfP d ⟨((k, _), s), _⟩ h)).trans
          (congrArg (fun φ : ((R : SSet.{u}) ⊗ Z) ⊗ Δ[1] ⟶ C => φ.app d ((⟨k, h⟩, z), s)) hRH))
    (by rw [Category.assoc, hAH]; rfl)
    (by
      ext d ⟨⟨⟨k, s⟩, hy⟩, x⟩
      refine Eq.symm ?_
      change f.app d (⟨((k, j.app d x), s), _⟩) = GA.app d ((k, x), s)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases i
        · exact (hf₀ d _ rfl).trans
            (congrArg (fun φ : K ⊗ A ⟶ T => φ.app d (k, x)) hA₀).symm
        · exact (hf₁ d _ rfl).trans
            (congrArg (fun φ : K ⊗ A ⟶ T => φ.app d (k, x)) hA₁).symm
      · exact (hfP d ⟨((k, _), s), _⟩ h).trans
          (congrArg (fun φ : ((R : SSet.{u}) ⊗ A) ⊗ Δ[1] ⟶ T => φ.app d ((⟨k, h⟩, x), s))
            hAR).symm)
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d) (i : Fin 2),
      (k, endSimplex d i) ∈ S.obj d := fun d k i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (E.map _ (by simp [E, boundary_obj_eq_univ])))
  let sw' : ∀ W : SSet.{u}, (K ⊗ W) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ W := fun W =>
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (snd _ _))
      (fst _ _ ≫ snd _ _)
  refine ⟨sw' Z ≫ G, ?_, ?_, ?_, ?_, ?_⟩
  · ext d ⟨k, z⟩
    exact (congrArg (fun φ : (S : SSet.{u}) ⊗ Z ⟶ T => φ.app d (⟨_, hmem d k 0⟩, z)) hGS).trans
      (hf₀ d _ rfl)
  · ext d ⟨k, z⟩
    exact (congrArg (fun φ : (S : SSet.{u}) ⊗ Z ⟶ T => φ.app d (⟨_, hmem d k 1⟩, z)) hGS).trans
      (hf₁ d _ rfl)
  · ext d ⟨⟨k, x⟩, s⟩
    exact congrArg (fun φ : (K ⊗ Δ[1]) ⊗ A ⟶ T => φ.app d ((k, s), x)) hGA
  · ext d ⟨⟨⟨k, hk⟩, z⟩, s⟩
    exact (congrArg (fun φ : (S : SSet.{u}) ⊗ Z ⟶ T =>
      φ.app d (⟨(k, s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hk)⟩, z)) hGS).trans
      (hfP d ⟨((k, z), s), _⟩ hk)
  · rw [Category.assoc, hG]
    rfl

/-- A slice maps to the slice of its image and the source of the fibration by a left
fibration. -/
theorem leftFibrations_postcomp_apex (hπ : leftFibrations π) (p : K ⟶ T) :
    leftFibrations (pullback.lift (postcomp π rfl) (forget p) (postcomp_forget π rfl) :
      altSlice p ⟶ pullback (forget (p ≫ π)) π) := by
  intro _ _ j hj
  refine ⟨fun {s w} sq => ?_⟩
  obtain ⟨GA, va, a₀, a₁, rfl⟩ := exists_lift_eq s
  obtain ⟨H, vC, k₀, k₁, hH⟩ := exists_lift_eq (w ≫ pullback.fst _ _)
  let v := w ≫ pullback.snd _ _
  have hvC : v ≫ π = vC := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← hH, lift_forget']
  have h₁ := congrArg (· ≫ pullback.fst _ _) sq.w
  simp only [Category.assoc, pullback.lift_fst, lift_postcomp] at h₁
  rw [← hH, comp_lift] at h₁
  obtain ⟨hAH, -⟩ := eq_of_lift_eq h₁
  have h₂ := congrArg (· ≫ pullback.snd _ _) sq.w
  simp only [Category.assoc, pullback.lift_snd, lift_forget'] at h₂
  obtain ⟨e⟩ : Nonempty (((⊥ : K.Subcomplex) : SSet.{u}) ⊗ _ ⊗ Δ[1] ⟶ T) :=
    exists_hom_bot_tensor K _ T
  let GR : (((⊥ : K.Subcomplex) : SSet.{u}) ⊗ _) ⊗ Δ[1] ⟶ T := (α_ _ _ _).hom ≫ e
  have hbot : ∀ {W U : SSet.{u}} (f g : (((⊥ : K.Subcomplex) : SSet.{u}) ⊗ W) ⊗ Δ[1] ⟶ U),
      f = g := fun f g => by ext d ⟨⟨⟨x, hx⟩, -⟩, -⟩; exact hx.elim
  obtain ⟨G, hG₀, hG₁, hGA, -, hG⟩ := exists_cylinder_lift hπ (⊥ : K.Subcomplex) j
    (leftHornInclusions_le_leftAnodyne _ hj) H (fst _ _ ≫ p) (snd _ _ ≫ v) GA GR
    (by rw [Category.assoc, k₀]) (by rw [Category.assoc, hvC, k₁])
    (by rw [a₀, whiskerLeft_fst_assoc]) (by rw [a₁, whiskerLeft_snd_assoc, h₂])
    hAH (by ext d ⟨⟨x, hx⟩, -⟩; exact hx.elim) (by ext d ⟨⟨x, hx⟩, -⟩; exact hx.elim)
    (hbot _ _) (hbot _ _)
  refine ⟨⟨⟨lift G v hG₀ hG₁, ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [comp_lift]
    congr 1
    exact h₂.symm
  · rw [Category.assoc, pullback.lift_fst, lift_postcomp, ← hH]
    congr 1
  · rw [Category.assoc, pullback.lift_snd, lift_forget']

/-- A slice maps to the slice of its image and its restriction along a monomorphism of shapes by
a left fibration. -/
theorem leftFibrations_postcomp_restrict (hπ : leftFibrations π) (i : L ⟶ K) [Mono i]
    (p : K ⟶ T) :
    leftFibrations (pullback.lift (restrict i p) (postcomp π rfl) (restrict_postcomp π i p) :
      altSlice p ⟶ pullback (postcomp π (Category.assoc i p π)) (restrict i (p ≫ π))) := by
  intro _ _ j hj
  refine ⟨fun {s w} sq => ?_⟩
  obtain ⟨GA, va, a₀, a₁, rfl⟩ := exists_lift_eq s
  obtain ⟨GL, v, l₀, l₁, hL⟩ := exists_lift_eq (w ≫ pullback.fst _ _)
  obtain ⟨H, vC, k₀, k₁, hH⟩ := exists_lift_eq (w ≫ pullback.snd _ _)
  have hc : (w ≫ pullback.fst _ _) ≫ postcomp π (Category.assoc i p π) =
      (w ≫ pullback.snd _ _) ≫ restrict i (p ≫ π) := by
    simp only [Category.assoc, pullback.condition]
  rw [← hL, ← hH, lift_postcomp, lift_restrict] at hc
  obtain ⟨hLH, hvC⟩ := eq_of_lift_eq hc
  have h₁ := congrArg (· ≫ pullback.fst _ _) sq.w
  simp only [Category.assoc, pullback.lift_fst] at h₁
  rw [← hL, lift_restrict, comp_lift] at h₁
  obtain ⟨hAL, hva⟩ := eq_of_lift_eq h₁
  have h₂ := congrArg (· ≫ pullback.snd _ _) sq.w
  simp only [Category.assoc, pullback.lift_snd, lift_postcomp] at h₂
  rw [← hH, comp_lift] at h₂
  obtain ⟨hAH, -⟩ := eq_of_lift_eq h₂
  let R : K.Subcomplex := Subcomplex.range i
  let e : L ≅ (R : SSet.{u}) := asIso (Subcomplex.toRange i)
  have he : e.inv ≫ i = R.ι := (Iso.inv_comp_eq _).2 (Subcomplex.toRange_ι _).symm
  obtain ⟨G, hG₀, hG₁, hGA, hGR, hG⟩ := exists_cylinder_lift hπ R j
    (leftHornInclusions_le_leftAnodyne _ hj) H (fst _ _ ≫ p) (snd _ _ ≫ v) GA
    ((e.inv ▷ _) ▷ _ ≫ GL)
    (by rw [Category.assoc, k₀]) (by rw [Category.assoc, hvC, k₁])
    (by rw [a₀, whiskerLeft_fst_assoc]) (by rw [a₁, whiskerLeft_snd_assoc, hva])
    hAH
    (by rw [ι₀_comp_assoc, l₀, whiskerRight_fst_assoc, whiskerRight_fst_assoc, reassoc_of% he])
    (by rw [ι₁_comp_assoc, l₁, whiskerRight_snd_assoc, whiskerRight_snd_assoc])
    (by rw [Category.assoc, hLH, ← comp_whiskerRight_assoc, ← comp_whiskerRight, he])
    (by
      ext d ⟨⟨r, x⟩, t⟩
      refine Eq.trans ?_ (congrArg (fun φ : (L ⊗ _) ⊗ Δ[1] ⟶ T =>
        φ.app d ((e.inv.app d r, x), t)) hAL)
      exact congrArg (fun k => GA.app d ((k, x), t))
        (congrArg (fun φ : (R : SSet.{u}) ⟶ K => φ.app d r) he).symm)
  refine ⟨⟨⟨lift G v hG₀ hG₁, ?_, pullback.hom_ext ?_ ?_⟩⟩⟩
  · rw [comp_lift]
    congr 1
    exact hva.symm
  · rw [Category.assoc, pullback.lift_fst, lift_restrict, ← hL]
    congr 1
    rw [← cancel_epi ((e.inv ▷ _) ▷ Δ[1]), ← hGR, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
      he]
  · rw [Category.assoc, pullback.lift_snd, lift_postcomp, ← hH]
    congr 1

/-- The slice under a vertex maps to the slice under its image by a trivial fibration. -/
theorem trivialFibrations_postcomp_vertex (hπ : leftFibrations π) (x : T _⦋0⦌)
    {x' : (Δ[0] : SSet.{u}) ⟶ C} (hx : const x ≫ π = x') :
    trivialFibrations (postcomp π hx : altSlice (const x) ⟶ altSlice x') := by
  subst hx
  intro A Z j hj
  have : Mono j := hj
  refine ⟨fun {s w} sq => ?_⟩
  obtain ⟨GA, va, a₀, a₁, rfl⟩ := exists_lift_eq s
  obtain ⟨H, vC, k₀, k₁, rfl⟩ := exists_lift_eq w
  have h := sq.w
  rw [lift_postcomp, comp_lift] at h
  obtain ⟨hAH, -⟩ := eq_of_lift_eq h
  have : Mono ((Δ[0] : SSet.{u}) ◁ j) := by
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨k, y⟩ ⟨k', y'⟩ e
    exact Prod.ext (congrArg (fun z => z.1) e)
      ((mono_iff_injective (j.app d)).1 inferInstance (congrArg (fun z => z.2) e))
  obtain ⟨G, hG, hGA, hG₀⟩ := hπ.exists_homotopy_lift ((Δ[0] : SSet.{u}) ◁ j) H GA
    (fst _ _ ≫ const x) hAH (by rw [Category.assoc, k₀])
    (by rw [a₀, whiskerLeft_fst_assoc])
  let v : Z ⟶ T := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) ≫
    ι₁ ≫ G
  have hv : ι₁ ≫ G = snd _ _ ≫ v := by
    ext d ⟨o, y⟩
    exact congrArg (fun o => (ι₁ ≫ G).app d (o, y))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  refine ⟨⟨⟨lift G v hG₀ hv, ?_, ?_⟩⟩⟩
  · rw [comp_lift]
    congr 1
    ext d y
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[0] ⊗ A : SSet.{u}) ⟶ T => φ.app d
      ((stdSimplex.isTerminalObj₀.from A).app d y, y)) a₁)
    rw [← hGA]
    exact congrArg (fun o => (ι₁ ≫ G).app d (o, j.app d y))
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
  · rw [lift_postcomp]
    congr 1
    ext d y
    refine (congrArg (fun φ : (Δ[0] ⊗ Z : SSet.{u}) ⟶ C => φ.app d
      ((stdSimplex.isTerminalObj₀.from Z).app d y, y)) (hG ▸ k₁ :
        ι₁ ≫ G ≫ π = snd _ _ ≫ vC)).trans ?_
    rfl

variable [Quasicategory C]

/-- Restriction of slices along a monomorphism of shapes that is orthogonal to the fat slices
over all objects is a trivial fibration. -/
theorem trivialFibrations_restrict_of_isOrth (i : L ⟶ K) [Mono i] (p : K ⟶ C)
    (hi : ∀ z : C _⦋0⦌, IsOrth (altSliceOver.forget (yonedaEquiv.symm z : Δ[0] ⟶ C)) p i) :
    trivialFibrations (restrict i p) := by
  refine (leftFibrations_restrict i p).rlp_monomorphisms_of_fibres fun t n s hs => ?_
  obtain ⟨Gu, vu, u₀, u₁, rfl⟩ := exists_lift_eq s
  obtain ⟨Gv, vv, v₀, v₁, hGv⟩ := exists_lift_eq (const t : Δ[n] ⟶ altSlice (i ≫ p))
  let z : C _⦋0⦌ := (forget (i ≫ p)).app _ t
  have hvv : vv = const z := by
    have h := congrArg (· ≫ forget (i ≫ p)) hGv
    simpa only [lift_forget', const_comp] using h
  rw [← comp_const (f := ∂Δ[n].ι), ← hGv, lift_restrict, comp_lift] at hs
  obtain ⟨huv, hvu⟩ := eq_of_lift_eq hs
  let sw : ∀ A B : SSet.{u}, A ⊗ B ⟶ B ⊗ A := fun A B =>
    CartesianMonoidalCategory.lift (snd A B) (fst A B)
  obtain ⟨fu, hfu, hfu'⟩ := exists_lift_of_cocone (z := z) (snd _ K ≫ p) (sw _ K ▷ Δ[1] ≫ Gu)
    (by rw [ι₀_comp_assoc, u₀, lift_fst_assoc])
    (by rw [ι₁_comp_assoc, u₁, hvu, hvv, comp_const, comp_const, comp_const])
  obtain ⟨fv, hfv, hfv'⟩ := exists_lift_of_cocone (z := z) (snd _ L ≫ i ≫ p)
    (sw _ L ▷ Δ[1] ≫ Gv) (by rw [ι₀_comp_assoc, v₀, lift_fst_assoc])
    (by rw [ι₁_comp_assoc, v₁, hvv, comp_const, comp_const])
  obtain ⟨g, hgv, hgu, hg⟩ := hi z ∂Δ[n] fv fu hfv' hfu' (altSliceOver.hom_ext_cocone (by
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, hfv, hfu]
    ext d ⟨⟨y, b⟩, t⟩
    exact (congrArg (fun φ : (L ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app d ((b, y), t))
      huv).symm))
  let G : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ C := sw K _ ▷ Δ[1] ≫ g ▷ Δ[1] ≫ altSliceOver.cocone z
  have G₀ : ι₀ ≫ G = fst K _ ≫ p := by
    rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg, lift_snd_assoc]
  have G₁ : ι₁ ≫ G = snd K Δ[n] ≫ const z := by
    rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, comp_const, comp_const]
  refine ⟨lift G (const z) G₀ G₁, ?_, ?_⟩
  · rw [comp_lift]
    congr 1
    · have e := congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.cocone z) hgu
      simp only [comp_whiskerRight_assoc, hfu] at e
      ext d ⟨⟨b, y⟩, t⟩
      exact congrArg (fun φ : ((∂Δ[n] : SSet.{u}) ⊗ K) ⊗ Δ[1] ⟶ C => φ.app d ((y, b), t)) e
    · rw [hvu, hvv]
  · rw [lift_restrict, ← hGv]
    congr 1
    · have e := congrArg (fun f => f ▷ Δ[1] ≫ altSliceOver.cocone z) hgv
      simp only [comp_whiskerRight_assoc, hfv] at e
      ext d ⟨⟨b, y⟩, t⟩
      exact congrArg (fun φ : (Δ[n] ⊗ L) ⊗ Δ[1] ⟶ C => φ.app d ((y, b), t)) e
    · exact hvv.symm

/-- Restriction of slices from a family of simplices, indexed by `J`, to their last vertices is a
trivial fibration. -/
theorem trivialFibrations_restrict_lastVertices (J : SSet.{u}) (d : ℕ) (p : J ⊗ Δ[d] ⟶ C) :
    trivialFibrations (restrict (CartesianMonoidalCategory.lift (𝟙 J)
      (const (stdSimplex.obj₀Equiv.symm (Fin.last d))) : J ⟶ J ⊗ Δ[d]) p) := by
  let i : J ⟶ J ⊗ Δ[d] :=
    CartesianMonoidalCategory.lift (𝟙 J) (const (stdSimplex.obj₀Equiv.symm (Fin.last d)))
  have : Mono i := SplitMono.mono ⟨fst _ _, lift_fst _ _⟩
  refine trivialFibrations_restrict_of_isOrth i p fun z =>
    IsOrth.iso_comp (asIso (Subcomplex.toRange i)) (i := (Subcomplex.range i).ι)
      ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_of_deformation _ p
        ((α_ J Δ[d] Δ[1]).hom ≫ J ◁ deformToLast d) ?_ ?_ ?_)
  · ext m x
    · rfl
    · exact congrArg (fun φ : (Δ[d] : SSet.{u}) ⟶ Δ[d] => φ.app m x.2) (ι₀_deformToLast d)
  · rintro m x t ⟨y, rfl⟩
    refine ⟨y, Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => ?_)⟩
    change Fin.last d = ite _ _ _
    split_ifs with h <;> rfl
  · intro m x
    exact ⟨x.1, Prod.ext rfl (deformToLast_app_one d m x.2).symm⟩

end InfinityCat.altSlice
