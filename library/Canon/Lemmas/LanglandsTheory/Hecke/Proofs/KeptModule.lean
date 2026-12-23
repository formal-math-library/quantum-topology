import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.StepChanges
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.CartesianChains
import Canon.Lemmas.LanglandsTheory.HeckeSteps.KeptPositions

/-!
# Objects correspond below kept positions under the module

Along a part at the module with nothing after it in which nothing acts in the first map and every
colour that acts in the part has one input with the same labels, the nodes are those of the part,
so the chains on the curve lift backwards and objects correspond.

## Main results

* `LanglandsTheory.Hecke.isNodeBijective_of_kept`: the nodes are those of the part.
* `LanglandsTheory.Hecke.objectsCorrespond_module_below`: objects correspond.
-/

universe u v

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open LanglandsStatement.ModuleOperation

noncomputable section

namespace LanglandsTheory.Hecke

/-- A part at the module with nothing after it, where nothing acts first and every colour that
acts has one input with the same labels, has the nodes of the whole. -/
theorem isNodeBijective_of_kept {a b z : HeckeActionOperad.{u}} {w : a ⟶ z} {g : b ⟶ z}
    (o : (⟨a, z, w⟩ : ModuleOperation.{u}) ⟶ ⟨b, z, g⟩) (hpost : o.post = 𝟙 z)
    (hact : ∀ p, o.pre.act p = none)
    (hkept : ∀ x, (g.act x).isSome → HeckeSteps.IsKeptColour o.pre x) : IsNodeBijective o := by
  have ew : w = o.pre.comp g :=
    (fac_hom o).trans (congrArg o.pre.comp ((congrArg g.comp hpost).trans (Hom.comp_id g)))
  have hl : Function.Bijective (labelMap o) := by
    rw [show labelMap o = fun i => i from congrArg Hom.label hpost]
    exact Function.bijective_id
  -- the acting colours of the whole are the inputs of those of the part
  have over : ∀ p ∈ actingInputs (⟨a, z, w⟩ : ModuleOperation.{u}), ∃ x,
      o.pre.points.index p = some x ∧ IsActingHecke g.act x := by
    rintro p ⟨hp, hk⟩
    rw [ew] at hp
    obtain h | ⟨x, hx, hgx⟩ := (isSome_compAct o.pre g p).1 hp
    · simp [hact p] at h
    · exact ⟨x, hx, hgx, o.pre.points.hecke_of_meets hx hk⟩
  have under : ∀ x, IsActingHecke g.act x → ∃ p,
      p ∈ actingInputs (⟨a, z, w⟩ : ModuleOperation.{u}) ∧ o.pre.points.index p = some x ∧
        (∀ q, o.pre.points.index q = some x → q = p) ∧
        ∀ j, Reaches (⟨b, z, g⟩ : ModuleOperation.{u}) x j →
          Reaches (⟨a, z, w⟩ : ModuleOperation.{u}) p j := by
    rintro x ⟨hgx, hk⟩
    obtain ⟨p, hp, hkind, hpx, hbij, -⟩ := hkept x hgx
    refine ⟨p, ⟨?_, hkind.trans hk⟩, hpx, fun q hq => (hp q).1 hq, ?_⟩
    · rw [ew]
      exact (isSome_compAct o.pre g p).2 (Or.inr ⟨x, hpx, hgx⟩)
    · rintro j ⟨l, hl, i, rfl⟩
      obtain ⟨i', rfl⟩ := hbij.2 i
      refine ⟨fun i => l (o.pre.points.label p x hpx i), ?_, i', rfl⟩
      refine ((congrArg (fun e : a ⟶ z => e.act p) ew).trans
        (compAct_of_index o.pre g hpx)).trans ?_
      rw [show g.act x = some l from hl]
      rfl
  have mem : ∀ (n : GlobalNode (⟨b, z, g⟩ : ModuleOperation.{u})) {p x},
      o.pre.points.index p = some x → p ∈ actingInputs (⟨a, z, w⟩ : ModuleOperation.{u}) →
        (p ∈ (n.lift o).inputs ↔ x ∈ n.inputs) := fun n {p x} hpx hp => by
    refine ⟨fun ⟨_, h⟩ => ?_, fun h => ⟨hp, Or.inr ⟨x, hpx, h⟩⟩⟩
    obtain h | ⟨x', hx', h⟩ := h
    · simp [hact p] at h
    · exact Option.some_injective _ (hpx.symm.trans hx') ▸ h
  refine ⟨⟨fun n m e => GlobalNode.ext (Set.ext fun x => ?_)
    (hl.1.image_injective (congrArg GlobalNode.punctured e)), fun n => ?_⟩,
    fun {n m} hnm => ⟨(Set.image_subset_image_iff hl.1).1 hnm.1, fun x hx j hj => ?_⟩, hl⟩
  · constructor <;> intro hx
    · obtain ⟨p, hp, hpx, -⟩ := under x (n.inputs_subset hx)
      exact (mem m hpx hp).1 (e ▸ (mem n hpx hp).2 hx)
    · obtain ⟨p, hp, hpx, -⟩ := under x (m.inputs_subset hx)
      exact (mem n hpx hp).1 (e.symm ▸ (mem m hpx hp).2 hx)
  · let n' : GlobalNode (⟨b, z, g⟩ : ModuleOperation.{u}) :=
      { inputs := {x | IsActingHecke g.act x ∧ ∃ p ∈ n.inputs, o.pre.points.index p = some x}
        punctured := labelMap o ⁻¹' n.punctured
        inputs_subset := fun _ h => h.1
        mem_of_before := fun x y hxy hy => by
          obtain ⟨hy, q, hq, hqy⟩ := hy
          obtain ⟨hx, -⟩ := g.acting_of_before x y hxy
          obtain ⟨p, hp, hpx, -⟩ := under x hx
          refine ⟨hx, p, n.mem_of_before p q ?_ hq, hpx⟩
          rw [ew]
          exact ⟨(ew ▸ hp :), (ew ▸ n.inputs_subset hq :),
            Or.inr (Or.inr ⟨x, y, hpx, hqy, Or.inl hxy⟩)⟩ }
    refine ⟨n', GlobalNode.ext (Set.ext fun p => ?_) (Set.image_preimage_eq _ hl.2)⟩
    constructor
    · intro hp
      obtain ⟨x, hpx, hx⟩ := over p hp.1
      obtain ⟨-, q, hq, hqx⟩ := (mem n' hpx hp.1).1 hp
      obtain ⟨p', -, -, hu, -⟩ := under x hx
      exact (hu p hpx).trans (hu q hqx).symm ▸ hq
    · intro hp
      obtain ⟨x, hpx, hx⟩ := over p (n.inputs_subset hp)
      exact (mem n' hpx (n.inputs_subset hp)).2 ⟨hx, p, hp, hpx⟩
  · have hact' : IsActingHecke g.act x := by
      by_contra h
      exact hx (iff_of_false (fun h' => h (n.inputs_subset h')) fun h' => h (m.inputs_subset h'))
    obtain ⟨p, hp, hpx, -, hreach⟩ := under x hact'
    obtain ⟨j', hj', e⟩ := hnm.2 p
      (fun h => hx (((mem n hpx hp).symm.trans h).trans (mem m hpx hp))) j (hreach j hj)
    rw [show labelMap o = fun i => i from congrArg Hom.label hpost] at e
    exact e ▸ hj'

section Cartesian

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}

/-- A strongly cartesian map over a constant algebra is a backward lift. -/
theorem backLift_of_isStronglyCartesian {ρ σ : B} {f : ρ ⟶ σ} {R : CommAlgCat.{u} k} {x b : C}
    {m : x ⟶ b} (hm : p.IsStronglyCartesian ((f, 𝟙 R) : ((ρ, R) : B × _) ⟶ (σ, R)) m) :
    IsMapOver p f m ∧ ∀ (a' : C) (g : a' ⟶ b), IsMapOver p f g →
      ∃! χ : a' ⟶ x, IsMapOver p (𝟙 ρ) χ ∧ χ ≫ m = g := by
  have := hm
  let F : ((ρ, R) : B × CommAlgCat.{u} k) ⟶ (σ, R) := (f, 𝟙 R)
  have hx : p.obj x = (ρ, R) := IsHomLift.domain_eq p F m
  have hb : p.obj b = (σ, R) := IsHomLift.codomain_eq p F m
  have hx₁ := congrArg Prod.fst hx
  have hx₂ := congrArg Prod.snd hx
  have hb₁ := congrArg Prod.fst hb
  have hb₂ := congrArg Prod.snd hb
  refine ⟨⟨hx₁, hb₁, hx₂.trans hb₂.symm, (IsHomLift.fac' p F m).trans
    (Prod.ext (by simp [F]) (by simp [F]))⟩, fun a' g hg => ?_⟩
  obtain ⟨ha, _, h, e⟩ := hg
  let w : p.obj a' ⟶ ((ρ, R) : B × CommAlgCat.{u} k) :=
    Prod.mkHom (eqToHom ha) (eqToHom (h.trans hb₂))
  have : p.IsHomLift (w ≫ F) g :=
    IsHomLift.of_fac' _ _ _ rfl hb (e.trans (Prod.ext (by simp [w, F]) (by simp [w, F])))
  obtain ⟨χ, ⟨hχ, hχm⟩, hu⟩ := Functor.IsStronglyCartesian.universal_property p F m
    (g := w) (f' := w ≫ F) rfl g
  refine ⟨χ, ⟨⟨ha, hx₁, h.trans (hb₂.trans hx₂.symm), (IsHomLift.fac' p w χ).trans
    (Prod.ext (by simp [w]) (by simp [w]))⟩, hχm⟩, ?_⟩
  rintro χ' ⟨⟨_, _, _, e'⟩, hχ'⟩
  exact hu χ' ⟨IsHomLift.of_fac' _ _ _ rfl hx (e'.trans (Prod.ext (by simp [w]) (by simp [w]))),
    hχ'⟩

end Cartesian

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [CharZero k] in
/-- **Objects correspond below kept positions under the module**: along a part at the module
with nothing after it, when every position under the module is kept. -/
theorem objectsCorrespond_module_below (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) {g : b ⟶ z} {w : a ⟶ z}
    (hbelow : ∀ d, positionMap HeckeActionOperad.toFinPtd g d =
        some (Fin.natAdd _ (Fin.last _) : Fin z.positions) → HeckeSteps.IsKeptPosition h d)
    (f : (⟨a, z, w, Fin.natAdd _ (Fin.last _)⟩ :
        Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, Fin.natAdd _ (Fin.last _)⟩)
    (hpre : f.pre = h) (hpost : f.post = 𝟙 z) : ObjectsCorrespond χ hχ hG f := by
  intro R _
  subst hpre
  let o : (⟨a, z, w⟩ : ModuleOperation.{u + 1}) ⟶ ⟨b, z, g⟩ := f
  have hmod : HeckeSteps.IsKeptModule f.pre :=
    (HeckeSteps.isKeptPosition_module f.pre).1
      (hbelow _ (positionsMap_modulePosition g))
  have ho : IsNodeBijective o := isNodeBijective_of_kept o hpost hmod.1 fun x hx =>
    (HeckeSteps.isKeptPosition_castAdd f.pre x).1 (hbelow _ (by
      change positionsMap g (Fin.castAdd _ x) = _
      simp [positionsMap, hx]))
  refine isEquivalence_fiber_operationTransport_of_backLift
    (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG) f R
    fun y hy _ => ?_
  obtain ⟨A, rfl, hA⟩ := exists_left_of_module χ hχ y ⟨b, z, g⟩ hy
  obtain ⟨x, m, hm⟩ : ∃ (x : HeckeChain χ hχ) (m : x ⟶ Collage.left A),
      (HeckeChain.toBase χ hχ).IsStronglyCartesian
        ((f, 𝟙 A.chain.algebra) :
          ((_, A.chain.algebra) : HeckeOperationWithAlgebra k) ⟶ (_, A.chain.algebra)) m := by
    have key : ∀ (σ : ModuleOperation.{u + 1}) (o' : (⟨a, z, w⟩ : ModuleOperation.{u + 1}) ⟶ σ),
        A.chain.operation = σ → IsNodeBijective o' →
        ∃ (x : HeckeChain χ hχ) (m : x ⟶ Collage.left A),
          (HeckeChain.toBase χ hχ).IsStronglyCartesian
            ((ModuleOperation.toOperation.map o', 𝟙 A.chain.algebra) :
              ((_, A.chain.algebra) : HeckeOperationWithAlgebra k) ⟶
                (σ.toOperationObj, A.chain.algebra)) m := by
      rintro σ o' rfl ho'
      exact exists_isStronglyCartesian_left χ hχ A ho'
    exact key _ o hA ho
  exact ⟨x, m, backLift_of_isStronglyCartesian hm⟩

end LanglandsTheory.Hecke

end
