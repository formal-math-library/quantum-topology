import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointBaseChange
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.CanonicalScalars
import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SingleClasses
import Canon.Lemmas.LanglandsTheory.RepresentationSheaf.FrameClasses
import Mathlib.Algebra.Algebra.Rat

/-!
# From classes at lifts of the trivial torsors to classes at the frames

Dg points model the points, so a frame at a dg point gives a unique map to it from the lift of its
torsor.  Classes of a representation at the lifts are carried by these maps to every frame, and
there they are free, move by the changes of frames and respect the maps of dg points.

## Main results

* `LanglandsTheory.HasFreeClasses.map_sheafPointHomology`;
* `LanglandsTheory.scalars_eq_canonicalScalars`;
* `LanglandsTheory.hasFrameClasses_of_lifts`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement
open scoped TensorProduct
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

namespace LanglandsTheory

variable {k : Type u} [Field k] [Algebra ℚ k] {Y : Prestack k}
  {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- Free classes of a sheaf at a dg point go along every map of dg points to free classes. -/
theorem HasFreeClasses.map_sheafPointHomology [Quasicategory (Prestack.dgPoints Y : SSet.{u + 1})]
    {d : ℕ} {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {a : ((truncation 2).obj (Prestack.dgPoints Y : SSet.{u + 1})).HomotopyCategory}
    (φ : a ⟶ hoObj y) {c : Fin d → ((Prestack.sheafPointHomology E).obj a).module}
    (h : HasFreeClasses ((Prestack.sheafSingle E).app _ a.as.as) c) :
    HasFreeClasses ((Prestack.sheafSingle E).app _ y) fun i =>
      ((Prestack.sheafPointHomology E).map φ).map (c i) := by
  obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective a
  change (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌ at z
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨w, hw, hfree⟩ := h
  refine ⟨fun i => pairPushCycle (Prestack.sheafEdge E ε) (w i), fun i => ?_,
    isFreelyGenerated_pushCycle ((SemifreePair.isCoCartesianEdge_edge_proj_iff _).1
      (Prestack.isCoCartesianEdge_edge_sheafEdge E ε)) hfree⟩
  refine (pairPushClass_mk (Prestack.sheafEdge E ε) (w i)).symm.trans ?_
  exact congrArg₂ (fun g z => RingModule.Hom.map g z)
    (Prestack.sheafPointHomology_map_homMk E ε).symm (hw i)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {n : ℕ} {η : powerClassifying k H n ⟶ Y.obj}
  {S : PowerTorsor k H n ⥤ ((truncation 2).obj
    (Prestack.dgPoints Y : SSet.{u + 1})).HomotopyCategory}
  (α : S ⋙ mapHomotopyCategory ((truncation 2).map (Prestack.dgPoints.point Y)) ≅
    nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map η.left))

/-- Natural scalars at lifts of the trivial torsors are the canonical ones. -/
theorem scalars_eq_canonicalScalars
    {θ : ∀ o : PowerTorsor k H n, o.base ⟶ ((Prestack.sheafPointHomology E).obj (S.obj o)).ring}
    (hθ : ∀ {o o' : PowerTorsor k H n} (f : o ⟶ o'),
      θ o ≫ ((Prestack.sheafPointHomology E).map (S.map f)).ring = f.base ≫ θ o')
    (o : PowerTorsor k H n) :
    θ o ≫ (Prestack.sheafPointRingIso E).inv.app (S.obj o) ≫
        (pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map (α.hom.app o) =
      canonicalScalars η o := by
  have : CharZero k := algebraRat.charZero k
  let R := pointRingFunctor (animatedAlgebras.piZero k) Y.proj
  let β : ∀ o : PowerTorsor k H n, o.base ⟶ R.obj
      ((nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map η.left)).obj o) := fun o =>
    θ o ≫ (Prestack.sheafPointRingIso E).inv.app (S.obj o) ≫ R.map (α.hom.app o)
  have hiso : ∀ o, IsIso (canonicalScalars η o) := fun o =>
    ((componentsAlgebraIso.app o.base).symm ≪≫ eqToIso (piZero_torsor (η := η) o).symm).isIso_hom
  have hβ : ∀ {o o' : PowerTorsor k H n} (f : o ⟶ o'),
      β o ≫ pointMap (animatedAlgebras.piZero k) Y.proj ((nerve.edgeMk f).map η.left) =
        f.base ≫ β o' := by
    intro o o' f
    have key : ∀ {A A' B B' C C' D D' : CommAlgCat.{u} k} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'}
        {d : D ⟶ D'} {t : A ⟶ B} {t' : A' ⟶ B'} {i : B ⟶ C} {i' : B' ⟶ C'} {r : C ⟶ D}
        {r' : C' ⟶ D'}, t ≫ b = a ≫ t' → b ≫ i' = i ≫ c → c ≫ r' = r ≫ d →
        (t ≫ i ≫ r) ≫ d = a ≫ t' ≫ i' ≫ r' := by
      intro A A' B B' C C' D D' a b c d t t' i i' r r' ht hi hr
      rw [← reassoc_of% ht, reassoc_of% hi, hr, Category.assoc, Category.assoc]
    refine (congrArg (β o ≫ ·) (pointRingFunctor_map_homMk (animatedAlgebras.piZero k) Y.proj
      ((nerve.edgeMk f).map η.left)).symm).trans ?_
    exact key (hθ f) ((Prestack.sheafPointRingIso E).inv.naturality (S.map f))
      ((Functor.whiskerRight α.hom R).naturality f)
  let δ : ∀ A : CommAlgCat.{u} k, A ⟶ A := fun A =>
    β (⟨A, PUnit.unit⟩ : PowerTorsor k H n) ≫
      (@inv _ _ _ _ (canonicalScalars η (⟨A, PUnit.unit⟩ : PowerTorsor k H n)) (hiso _))
  have hδ : δ o.base = 𝟙 o.base := by
    refine eq_id_of_natural δ (fun {A B} g => ?_) o.base
    let f : (⟨A, PUnit.unit⟩ : PowerTorsor k H n) ⟶ ⟨B, PUnit.unit⟩ := ⟨g, 1, rfl⟩
    have key : ∀ {A A' B B' : CommAlgCat.{u} k} {g : A ⟶ B} {p : A' ⟶ B'} {x y : A ⟶ A'}
        {x' y' : B ⟶ B'} [IsIso y] [IsIso y'], x ≫ p = g ≫ x' → y ≫ p = g ≫ y' →
        (x ≫ inv y) ≫ g = g ≫ x' ≫ inv y' := by
      intro A A' B B' g p x y x' y' _ _ hx hy
      rw [← reassoc_of% hx, Category.assoc]
      refine congrArg (x ≫ ·) ((IsIso.inv_comp_eq y).2 ?_)
      rw [reassoc_of% hy, IsIso.hom_inv_id, Category.comp_id]
    exact @key _ _ _ _ _ _ _ _ _ _ (hiso _) (hiso _) (hβ f) (canonicalScalars_naturality η f)
  have key : ∀ {A B : CommAlgCat.{u} k} {x y : A ⟶ B} [IsIso y], x ≫ inv y = 𝟙 A → x = y :=
    fun h => by rw [IsIso.comp_inv_eq, Category.id_comp] at h; exact h
  exact @key _ _ _ _ (hiso o) hδ

/-- The classes at level zero of scalars extended at another dg point. -/
theorem pairClass_scalarExtension {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {a : ((truncation 2).obj (Prestack.dgPoints Y : SSet.{u + 1})).HomotopyCategory}
    {M : SemifreeTuple k} (h : (Prestack.sheafPair E y).tuple = M) (j : Fin M.index.card)
    (φ : a ⟶ hoObj y) {A W : Type u} [CommRing A] [Algebra k A] [AddCommGroup W] [Module k W]
    (θ : A →ₐ[k] ((Prestack.sheafPointHomology E).obj a).ring)
    (cl : W →+ ((Prestack.sheafPointHomology E).obj a).module)
    (hcl : ∀ (r : k) v, cl (r • v) =
      algebraMap k ((Prestack.sheafPointHomology E).obj a).ring r • cl v)
    {c : A →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology}
    (hc : ∀ r, c r = pairRing h (((Prestack.sheafPointHomology E).map φ).ring.hom (θ r)))
    (hψ : ∀ (r : k) v,
      (pairClass h j).comp (((Prestack.sheafPointHomology E).map φ).map.comp cl) (r • v) =
        algebraMap k ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology r •
          (pairClass h j).comp (((Prestack.sheafPointHomology E).map φ).map.comp cl) v)
    (t : A ⊗[k] W) :
    pairClass h j (((Prestack.sheafPointHomology E).map φ).map (scalarExtension θ cl hcl t)) =
      scalarExtension c ((pairClass h j).comp (((Prestack.sheafPointHomology E).map φ).map.comp cl))
        hψ t := by
  induction t with
  | zero =>
    simp only [map_zero]
    exact map_zero _
  | add x y hx hy =>
    simp only [map_add]
    exact (map_add (pairClass h j) _ _).trans (congrArg₂ (· + ·) hx hy)
  | tmul r v =>
    exact ((congrArg (pairClass h j)
      (((Prestack.sheafPointHomology E).map φ).map_smul (θ r) (cl v))).trans
        (pairClass_smul h j _ _)).trans (congrArg (· • _) (hc r).symm)

set_option maxHeartbeats 400000 in
include α in
/-- **Classes of a representation at lifts of the trivial torsors give them at the frames.** -/
theorem hasFrameClasses_of_lifts (hT : InfinityCat.IsEquivalence (toAnimated k))
    {V : PowerRepresentation k H n}
    (hA : HasActionClasses V
      (S ⋙ mapHomotopyCategory ((truncation 2).map (Prestack.sheafSingle E)))) :
    HasFrameClasses η V E := by
  have hpt := Prestack.isEquivalence_dgPoints_fst hT Y
  have : Quasicategory (Prestack.dgPoints Y : SSet.{u + 1}) := hpt.1
  let L := mapHomotopyCategory ((truncation 2).map (Prestack.dgPoints.point Y))
  have : L.IsEquivalence := isEquivalence_hoFunctor_map hpt
  obtain ⟨θ, cls, hcls, hfree, hnat⟩ := hA
  let Γ := Prestack.sheafPointHomology E
  let h : ∀ {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k},
      tupleOf ((Prestack.sectionMap Y E).app _ y) = M → (Prestack.sheafPair E y).tuple = M :=
    fun {y M} hM => (Prestack.tuple_sheafPair E y).trans
      ((Prestack.tupleOf_sectionMap E y).symm.trans hM)
  -- the map from the lift of the torsor of a frame
  let ψ : ∀ {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y),
      S.obj e.torsor ⟶ hoObj y := fun {y} e =>
    L.preimage (α.hom.app e.torsor ≫ homMk e.edge.toTruncated)
  have hψ : ∀ {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y),
      L.map (ψ e) = α.hom.app e.torsor ≫ homMk e.edge.toTruncated :=
    fun e => L.map_preimage _
  have hscalar : ∀ {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y),
      θ e.torsor ≫ (Γ.map (ψ e)).ring = canonicalScalars η e.torsor ≫
        pointMap (animatedAlgebras.piZero k) Y.proj e.edge ≫
          (Prestack.sheafPointRing E y).hom := by
    intro y e
    let R := pointRingFunctor (animatedAlgebras.piZero k) Y.proj
    have hI := (Prestack.sheafPointRingIso E).hom.naturality (ψ e)
    have key : ∀ {A B C D G F : CommAlgCat.{u} k} {t : A ⟶ B} {g : B ⟶ F} {i : B ⟶ C}
        {j : C ⟶ B} {r : C ⟶ D} {a : D ⟶ G} {j' : G ⟶ F} {κ : A ⟶ D} {f : C ⟶ G},
        i ≫ j = 𝟙 _ → f ≫ j' = j ≫ g → f = r ≫ a → t ≫ i ≫ r = κ → t ≫ g = κ ≫ a ≫ j' := by
      intro A B C D G F t g i j r a j' κ f hij hfg hf hκ
      subst hκ hf
      rw [Category.assoc, Category.assoc] at *
      rw [hfg, reassoc_of% hij]
    exact key ((Prestack.sheafPointRingIso E).inv_hom_id_app (S.obj e.torsor)) hI
      ((congrArg R.map (hψ e)).trans ((R.map_comp _ _).trans
        (congrArg (R.map (α.hom.app e.torsor) ≫ ·)
          (pointRingFunctor_map_homMk (animatedAlgebras.piZero k) Y.proj e.edge))))
      (scalars_eq_canonicalScalars α (fun f => (hnat f).1) e.torsor)
  let Φ : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
      (_ : tupleOf ((Prestack.sectionMap Y E).app _ y) = M) (j : Fin M.index.card)
      (_ : TorsorFrame η y), V.carrier →+ (levelModule M j).homology 0 :=
    fun y M hM j e => (pairClass (h hM) j).comp ((Γ.map (ψ e)).map.comp (cls e.torsor))
  have hlin : ∀ {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y) (a : k) v,
      (Γ.map (ψ e)).map.comp (cls e.torsor) (a • v) =
        algebraMap k (Γ.obj (hoObj y)).ring a •
          (Γ.map (ψ e)).map.comp (cls e.torsor) v := fun e a v =>
    (congrArg (Γ.map (ψ e)).map (hcls e.torsor a v)).trans
      (((Γ.map (ψ e)).map_smul _ _).trans
        (congrArg (· • _) ((Γ.map (ψ e)).ring.hom.commutes a)))
  have hΦ : ∀ y M hM j e (a : k) v, Φ y M hM j e (a • v) =
      algebraMap k ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology a • Φ y M hM j e v :=
    fun y M hM j e a v => (congrArg (pairClass (h hM) j) (hlin e a v)).trans
      ((pairClass_smul (h hM) j _ _).trans (congrArg (· • _) ((pairRing (h hM)).commutes a)))
  refine ⟨Φ, hΦ, ?_, ?_, ?_⟩
  · intro y M hM j e b w hw
    obtain ⟨b₀, hb₀⟩ := hfree e.torsor
    obtain ⟨w₀, hw₀, hw₀f⟩ := HasFreeClasses.map_sheafPointHomology (E := E) (ψ e) hb₀
    exact isFreelyGenerated_pairClass (h hM) (hlin e) hw₀ hw hw₀f
  · rintro y M hM j e e' m ⟨s⟩ c hc v
    have hm : ψ e = S.map m ≫ ψ e' := by
      refine L.map_injective ((hψ e).trans (Eq.trans ?_ (L.map_comp _ _).symm))
      rw [hψ e']
      refine Eq.trans ?_ ((congrArg (· ≫ _) (α.hom.naturality m)).trans
        (Category.assoc _ _ _)).symm |>.trans (Category.assoc _ _ _)
      exact congrArg (α.hom.app e.torsor ≫ ·)
        (HomotopyCategory.homMk_comp_homMk s.toTruncated).symm
    have hc' : ∀ r, c r = pairRing (h hM) ((Γ.map (ψ e')).ring.hom ((θ e'.torsor).hom r)) :=
      fun r => (isScalars_eq e' hM (h hM) c hc r).trans
        (congrArg (fun g => pairRing (h hM) (g.hom r)) (hscalar e').symm)
    refine (congrArg (fun g => pairClass (h hM) j (RingModule.Hom.map g (cls e.torsor v)))
      ((congrArg Γ.map hm).trans (Γ.map_comp _ _))).trans ?_
    refine (congrArg (fun z => pairClass (h hM) j ((Γ.map (ψ e')).map z)) ((hnat m).2 v)).trans ?_
    exact pairClass_scalarExtension (h hM) j (ψ e')
      (θ e'.torsor).hom (cls e'.torsor) (hcls e'.torsor) hc' (hΦ y M hM j e') (V.frameChange m v)
  · intro ε S₁ M M' f hM hM' i j hij o e e' ⟨s⟩ v x x' hx hx'
    let ε' : SSet.Edge (X := (Prestack.dgPoints Y : SSet.{u + 1}))
        ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε) ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε) :=
      SSet.Edge.mk ε rfl rfl
    have hm : ψ ⟨o, e'⟩ = ψ ⟨o, e⟩ ≫ homMk ε'.toTruncated := by
      refine L.map_injective ((hψ ⟨o, e'⟩).trans (Eq.trans ?_ (L.map_comp _ _).symm))
      refine Eq.trans ?_ (congrArg (· ≫ _) (hψ ⟨o, e⟩)).symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (α.hom.app o ≫ ·) (HomotopyCategory.homMk_comp_homMk s.toTruncated).symm
    refine single_sub_mem_boundaries (f := Prestack.sheafEdge E ε')
      (SemifreePair.edge_edgeMap (ε'.map (Prestack.sheafSingle E))) (h hM) (h hM') hx ?_
    refine hx'.trans (congrArg (pairClass (h hM') j) ?_)
    refine (congrArg (fun g => RingModule.Hom.map g (cls o v))
      ((congrArg Γ.map hm).trans (Γ.map_comp _ _))).trans ?_
    exact congrArg (fun g => RingModule.Hom.map g ((Γ.map (ψ ⟨o, e⟩)).map (cls o v)))
      (Prestack.sheafPointHomology_map_homMk E ε')

end LanglandsTheory

end
