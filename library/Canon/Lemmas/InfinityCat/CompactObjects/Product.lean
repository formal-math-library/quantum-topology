import Canon.Lemmas.InfinityCat.CompactObjects.CompactVertices
import Canon.Lemmas.InfinityCat.Filtered.ProductSolvable
import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit

/-!
# Compact objects in finite products

An object of a finite product of quasicategories with small filtered colimits is compact if all
its components are: colimits are computed componentwise, the arrows out of a family into a cocone
are the families of arrows of the components, and problems on finitely many components are solved
one after the other along the filtered shape.

See more: Lurie, *Higher topos theory*, Lemma 5.3.4.10.

## Main results

* `InfinityCat.CommaFamily`: comma objects in a product are families of comma objects.
* `InfinityCat.isCardinalCompact_of_fan`: compactness componentwise.
-/

universe w u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  Cardinal

namespace InfinityCat

variable {ι : Type v} {Z : ι → SSet.{u}} {c : Fan Z} {E F : SSet.{u}} {p : E ⟶ c.pt} {q : F ⟶ c.pt}
  {p' : ∀ i, E ⟶ Z i} {q' : ∀ i, F ⟶ Z i}

/-- Maps from a comma object in a product to those of the components, through which the maps to
it over a map to the base are the families of maps to them. -/
structure CommaFamily (c : Fan Z) (p : E ⟶ c.pt) (q : F ⟶ c.pt) (p' : ∀ i, E ⟶ Z i)
    (q' : ∀ i, F ⟶ Z i) where
  /-- The maps to the components. -/
  map : ∀ i, comma p q ⟶ comma (p' i) (q' i)
  /-- They lie over the base. -/
  map_toProd : ∀ i, map i ≫ comma.toProd (p' i) (q' i) = comma.toProd p q
  /-- They compose cylinders with the projections. -/
  commaCylinder_map : ∀ (i : ι) {T : SSet.{u}} (k : T ⟶ comma p q),
    commaCylinder (k ≫ map i) = commaCylinder k ≫ c.proj i
  /-- A family over one map to the base comes from a map to the comma object. -/
  exists_lift : ∀ {T : SSet.{u}} (t : T ⟶ E ⊗ F) (f : ∀ i, T ⟶ comma (p' i) (q' i)),
    (∀ i, f i ≫ comma.toProd (p' i) (q' i) = t) →
      ∃ g : T ⟶ comma p q, g ≫ comma.toProd p q = t ∧ ∀ i, g ≫ map i = f i
  /-- A map to the comma object is determined by its components and its map to the base. -/
  hom_ext : ∀ {T : SSet.{u}} {g g' : T ⟶ comma p q},
    g ≫ comma.toProd p q = g' ≫ comma.toProd p q → (∀ i, g ≫ map i = g' ≫ map i) → g = g'

/-- Comma objects in a product are families of comma objects of the components. -/
theorem nonempty_commaFamily (hc : IsLimit c) (hp : ∀ i, p ≫ c.proj i = p' i)
    (hq : ∀ i, q ≫ c.proj i = q' i) : Nonempty (CommaFamily c p q p' q') := by
  have hex : ∀ i, ∃ m : comma p q ⟶ comma (p' i) (q' i),
      commaCylinder m = commaCylinder (𝟙 _) ≫ c.proj i ∧
        m ≫ comma.toProd (p' i) (q' i) = comma.toProd p q := fun i =>
    exists_commaCylinder_eq (p := p' i) (q := q' i) (comma.toProd p q) _
      (by rw [← Category.assoc, ι₀_commaCylinder, Category.id_comp, Category.assoc,
        Category.assoc, hp])
      (by rw [← Category.assoc, ι₁_commaCylinder, Category.id_comp, Category.assoc,
        Category.assoc, hq])
  choose m hm hmp using hex
  have hcyl : ∀ (i : ι) {T : SSet.{u}} (k : T ⟶ comma p q),
      commaCylinder (k ≫ m i) = commaCylinder k ≫ c.proj i := fun i T k => by
    rw [commaCylinder_comp, hm, ← Category.assoc, ← commaCylinder_comp, Category.comp_id]
  refine ⟨⟨m, hmp, hcyl, fun {T} t f hf => ?_, fun {T g g'} h₀ h => ?_⟩⟩
  · obtain ⟨g, hg, hgt⟩ := exists_commaCylinder_eq (p := p) (q := q) t
      (Fan.IsLimit.lift hc fun i => commaCylinder (f i))
      (Fan.IsLimit.hom_ext hc _ _ fun i => by
        simp only [Category.assoc, Fan.IsLimit.fac, hp, ι₀_commaCylinder, ← hf i])
      (Fan.IsLimit.hom_ext hc _ _ fun i => by
        simp only [Category.assoc, Fan.IsLimit.fac, hq, ι₁_commaCylinder, ← hf i])
    exact ⟨g, hgt, fun i => comma_hom_ext (by rw [hcyl, hg, Fan.IsLimit.fac])
      (by rw [Category.assoc, hmp, hgt, hf])⟩
  · refine comma_hom_ext (Fan.IsLimit.hom_ext hc _ _ fun i => ?_) h₀
    rw [← hcyl, ← hcyl, h i]

variable [∀ i, Quasicategory (Z i)] [Quasicategory c.pt]

/-- An object of a finite product of quasicategories with small filtered colimits is compact if
its components are. -/
theorem isCardinalCompact_of_fan [Finite ι] (hc : IsLimit c)
    (hcol : ∀ (i : ι) (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      SSet.IsCardinalFiltered.{w} ℵ₀ K → HasColimitsOfShape K (Z i))
    {a : c.pt _⦋0⦌} (ha : ∀ i, SSet.IsCardinalCompact.{w} ℵ₀ ((c.proj i).app _ a)) :
    SSet.IsCardinalCompact.{w} ℵ₀ a := by
  refine isCardinalCompact_of_solvable le_rfl fun K hKs hK d cc hcc n σ k u hu => ?_
  have := hK.1
  let y := coconeApex cc
  let h := coconeCylinder cc
  let ai := fun i => (c.proj i).app (op ⦋0⦌) a
  let yi := fun i => (c.proj i).app (op ⦋0⦌) y
  let hi := fun i => h ≫ c.proj i
  have hy : ι₁ ≫ h = SSet.const y := ι₁_coconeCylinder cc
  have hyi : ∀ i, ι₁ ≫ hi i = SSet.const (yi i) := fun i => ι₁_comp_comp_eq_const _ hy
  have hcomp : ∀ i, InfinityCat.IsColimitCocone (hi i) (yi i) := fun i =>
    preservesColimitsOfShape_fan_proj hc (fun j => hcol j K hKs hK) i h y
      (isColimitCocone_of_sset hcc)
  obtain ⟨L⟩ := nonempty_commaFamily hc (p := SSet.const (X := (Δ[0] : SSet.{u})) a)
    (q := legMap h) (p' := fun i => SSet.const (ai i)) (q' := fun i => legMap (hi i))
    (fun i => SSet.const_comp _ _) (fun i => Category.assoc _ _ _)
  obtain ⟨A⟩ := nonempty_commaFamily hc (p := SSet.const (X := (Δ[0] : SSet.{u})) a)
    (q := SSet.const (X := (Δ[0] : SSet.{u})) y) (p' := fun i => SSet.const (ai i))
    (q' := fun i => SSet.const (yi i))
    (fun i => SSet.const_comp _ _) (fun i => SSet.const_comp _ _)
  have hLproj : ∀ i, L.map i ≫ legProj (ai i) (hi i) = legProj a h := fun i =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) (L.map_toProd i))
  have hincl : ∀ i, apexIncl a hy ≫ L.map i = A.map i ▷ K ≫ apexIncl (ai i) (hyi i) := fun i => by
    refine comma_hom_ext ?_ (CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    · rw [L.commaCylinder_map, commaCylinder_comp (A.map i ▷ K), commaCylinder_apexIncl,
        commaCylinder_apexIncl, Category.assoc, ← A.commaCylinder_map, Category.id_comp,
        ← comp_whiskerRight_assoc, whiskerRight_fst, comp_whiskerRight_assoc]
      refine congrArg (_ ≫ ·) (Eq.trans ?_ (commaCylinder_comp (A.map i) (𝟙 _)))
      rw [Category.comp_id]
    · simp only [Category.assoc]
      refine (congrArg (apexIncl a hy ≫ ·) (hLproj i)).trans ?_
      refine (isPullback_apexIncl a hy).w.trans ?_
      rw [(isPullback_apexIncl (ai i) (hyi i)).w, ← comp_whiskerRight_assoc]
      exact congrArg (fun f => f ▷ K ≫ ι₁) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let qe := Eventual.pathEnd (legProj a h) (isPullback_apexIncl a hy)
  let qi := fun i => Eventual.pathEnd (legProj (ai i) (hi i)) (isPullback_apexIncl (ai i) (hyi i))
  let m := fun i => Eventual.pathMk (z := legProj (ai i) (hi i))
    (Eventual.pathEval (𝟙 (Eventual.pathSpace (legProj a h))) ≫ L.map i)
    (Eventual.pathBase (legProj a h))
    (by rw [Category.assoc, hLproj, Eventual.pathEval_comp, Category.id_comp])
  have hmEval : ∀ i {T : SSet.{u}} (g : T ⟶ Eventual.pathSpace (legProj a h)),
      Eventual.pathEval (g ≫ m i) = Eventual.pathEval g ≫ L.map i := fun i T g => by
    rw [← Eventual.pathEval_naturality, Eventual.pathEval_pathMk,
      Eventual.pathEval_naturality_assoc, Category.comp_id]
  have hbase : ∀ {T : SSet.{u}} (v : T ⟶ apexArrows a y) (t : T ⟶ K) (i : ι),
      lift (v ≫ A.map i) t ≫ apexProj (ai i) (yi i) ▷ K = lift v t ≫ apexProj a y ▷ K :=
    fun v t i => by
      rw [lift_whiskerRight, lift_whiskerRight]
      exact congrArg (fun f => lift f t) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have fam : Eventual.IsFibreFamily qe qi m A.map := by
    refine ⟨fun i => ?_, fun {T} v t f hf => ?_, fun {T g g'} hgq hgm => ?_⟩
    · refine (isPullback_apexIncl (ai i) (hyi i)).hom_ext ?_ ?_
      · rw [Category.assoc, Eventual.pathEnd_comp, Eventual.pathEval_pathMk, Category.assoc,
          ← hincl, ← Category.assoc qe, ← Category.id_comp qe, Category.assoc (𝟙 _),
          Eventual.pathEnd_comp, Category.assoc]
      · rw [Category.assoc, Eventual.pathEnd_base, Eventual.pathMk_base, Category.assoc,
          ← comp_whiskerRight]
        exact (Eventual.pathEnd_base _).symm.trans (congrArg (fun f => qe ≫ f ▷ K)
          (stdSimplex.isTerminalObj₀.hom_ext _ _))
    · let τ := lift v t ≫ apexProj a y ▷ K
      have hfb : ∀ i, f i ≫ Eventual.pathBase (legProj (ai i) (hi i)) = τ := fun i => by
        rw [← Eventual.pathEnd_base (isPullback_apexIncl (ai i) (hyi i)), ← Category.assoc, hf,
          hbase]
      obtain ⟨G, hG, hGi⟩ := L.exists_lift
        (lift (stdSimplex.isTerminalObj₀.from (T ⊗ Δ[1])) (τ ▷ Δ[1]))
        (fun i => Eventual.pathEval (f i)) fun i => CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
            rw [lift_snd, Category.assoc]
            exact (Eventual.pathEval_comp (f i)).trans (by rw [hfb]))
      have hG' : G ≫ legProj a h = τ ▷ Δ[1] := by
        rw [← Category.assoc, hG, lift_snd]
      refine ⟨Eventual.pathMk G τ hG', (isPullback_apexIncl a hy).hom_ext ?_ ?_, fun i => ?_⟩
      · rw [Category.assoc, Eventual.pathEnd_comp, Eventual.pathEval_pathMk]
        refine L.hom_ext (CartesianMonoidalCategory.hom_ext _ _
          (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) fun i => ?_
        · simp only [Category.assoc]
          refine (congrArg (ι₁ ≫ ·) hG').trans ?_
          rw [ι₁_comp, (isPullback_apexIncl a hy).w, ← Category.assoc]
        · rw [Category.assoc, hGi, Category.assoc, hincl, ← Category.assoc (lift v t),
            lift_whiskerRight, ← hf i, Category.assoc, Eventual.pathEnd_comp]
      · rw [Category.assoc, Eventual.pathEnd_base, Eventual.pathMk_base]
      · refine Eventual.path_hom_ext ?_ ?_
        · rw [hmEval, Eventual.pathEval_pathMk, hGi]
        · rw [Category.assoc, Eventual.pathMk_base, Eventual.pathMk_base, hfb]
    · have hb : g ≫ Eventual.pathBase _ = g' ≫ Eventual.pathBase _ := by
        rw [← Eventual.pathEnd_base (isPullback_apexIncl a hy), ← Category.assoc,
          ← Category.assoc]
        exact congrArg (· ≫ apexProj a y ▷ K) hgq
      refine Eventual.path_hom_ext (L.hom_ext (CartesianMonoidalCategory.hom_ext _ _
        (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) fun i => ?_) hb
      · simp only [Category.assoc]
        rw [Eventual.pathEval_comp, Eventual.pathEval_comp, hb]
      · rw [← hmEval, ← hmEval, hgm i]
  have hleft : ∀ i, leftFibrations (qi i) := fun i =>
    Eventual.leftFibrations_pathEnd _ (leftFibrations_comma_const_snd _ _)
  exact fam.solvable hleft
    (fun i _ _ hu' => (fibrewiseSolvable_of_isCardinalCompact le_rfl hK (hyi i) (hcomp i)
      (ha i)).solvable (hleft i) hu') hu

end InfinityCat
