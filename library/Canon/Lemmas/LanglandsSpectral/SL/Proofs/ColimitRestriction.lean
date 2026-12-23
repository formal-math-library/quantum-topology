import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.EquivalenceInvariance
import Canon.Lemmas.DerivedGeometry.MappingPrestack.OpenGluing
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.TowerAffine
import Canon.Lemmas.LanglandsSpectral.SL.SieveExtension
import Canon.Lemmas.SSet.MonoSequences

/-!
# Restriction to the colimit of a sequence is affine when restriction to its stages is

Over a quasicategory `S` with a left fibration to a quasicategory with colimits of small graphs,
let a sequence of left fibrations have a colimit that maps to a part `N` of `S` by a trivial
fibration.  If restriction of mapping objects into a left fibration `W` from `S` to every stage is
affine, so is restriction to `N`: the sequence is replaced by one of monomorphisms, mapping
objects then form a tower of left fibrations, and restriction along the trivial fibration is an
equivalence.

See more: Lurie, *Higher topos theory*, Propositions 4.2.3.10 and 2.2.3.13.

## Main results

* `LanglandsSpectral.isEquivalence_precomp_of_rlp`: restriction along trivial fibrations.
* `LanglandsSpectral.isAffineMorphism_partInclusion_of_isColimit`: the theorem.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet SSet.ArrowRetraction InfinityCat InfinityCat.altSlice DerivedGeometry
open InfinityCat.mappingFibration

noncomputable section

namespace LanglandsSpectral

/-- Triples along a composite of maps of ends. -/
theorem endMap_comp_endMap {S T : SSet.{u}} (q : T ⟶ S) {N N' N'' : Over S} (g : N'' ⟶ N')
    (h : N' ⟶ N) (k : N'' ⟶ N) (hk : g ≫ h = k) :
    endMap q g.left (Over.w g) ≫ endMap q h.left (Over.w h) = endMap q k.left (Over.w k) := by
  subst hk
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, endMap_point, endMap_point, endMap_point]
  · rw [Category.assoc, endMap_arrow, endMap_arrow, endMap_arrow]
  · rw [Category.assoc, endMap_end, endMap_end, reassoc_of% endMap_end]
    rfl

/-- Compatible maps out of the triples ending in the stages of a sequence are the restrictions of
one map out of the triples ending in its colimit. -/
theorem existsUnique_desc_endMap {S T : SSet.{u}} (q : T ⟶ S) {F : ℕ ⥤ SSet.{u}} {c : Cocone F}
    (hc : IsColimit c) (z : c.pt ⟶ S) {X : SSet.{u}}
    (e : ∀ n, arrowTriples q (c.ι.app n ≫ z) ⟶ X)
    (he : ∀ n : ℕ, endMap q (F.map (homOfLE n.le_succ))
      (c.w_assoc (homOfLE n.le_succ) z) ≫ e (n + 1) = e n) :
    ∃! w : arrowTriples q z ⟶ X, ∀ n, endMap q (c.ι.app n) rfl ≫ w = e n := by
  let G : ℕ ⥤ SSet.{u} := Functor.ofSequence (X := fun n => arrowTriples q (c.ι.app n ≫ z))
    fun n => endMap q (F.map (homOfLE n.le_succ)) (c.w_assoc (homOfLE n.le_succ) z)
  let α : G ⟶ F := NatTrans.ofSequence (fun n => tripleEnd q (c.ι.app n ≫ z)) fun n => by
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact endMap_end _ _ _
  let d : Cocone G :=
    { pt := arrowTriples q z
      ι := NatTrans.ofSequence (fun n => endMap q (c.ι.app n) rfl) fun n => by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (endMap_comp_endMap q
          (Over.homMk (U := Over.mk (c.ι.app n ≫ z)) (V := Over.mk (c.ι.app (n + 1) ≫ z))
            (F.map (homOfLE n.le_succ)) (c.w_assoc (homOfLE n.le_succ) z))
          (Over.homMk (V := Over.mk z) (c.ι.app (n + 1)) rfl)
          (Over.homMk (V := Over.mk z) (c.ι.app n) rfl)
          (Over.OverMorphism.ext (c.w _))).trans (Category.comp_id _).symm }
  obtain ⟨hd⟩ := isColimit_of_isPullback hc (d := d) α (tripleEnd q z)
    fun n => isPullback_endMap q (c.ι.app n) rfl
  let t : Cocone G :=
    { pt := X
      ι := NatTrans.ofSequence e fun n => by
        rw [Functor.ofSequence_map_homOfLE_succ]
        exact (he n).trans (Category.comp_id _).symm }
  exact ⟨hd.desc t, hd.fac t, fun w hw => hd.uniq t w hw⟩


variable {S : SSet.{u}} [Quasicategory S] {N N' : Over S} {W : Over S}

/-- **Restriction of mapping objects along a trivial fibration is an equivalence.** -/
theorem isEquivalence_precomp_of_rlp (π : N' ⟶ N)
    (hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π.left) (hW : leftFibrations W.hom) :
    InfinityCat.IsEquivalence (precomp π W).left := by
  obtain ⟨σ, -, hσ⟩ := exists_lift_of_rlp_mono hπ (⊥ : N.left.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to N'.left) (𝟙 N.left)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have hσS : σ ≫ N'.hom = N.hom := by rw [← Over.w π, reassoc_of% hσ]
  let s : N ⟶ N' := Over.homMk σ hσS
  have : Mono s.left := (SplitMono.mk π.left hσ).mono
  have hs : (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp s W).left := by
    refine rlp_precomp_of_restricts s hW fun x => ?_
    let T : Over S := Over.mk (SSet.const x : (Δ[0] : SSet.{u}) ⟶ S)
    have : Mono ((arrowsOutMap s).app T).left := by
      rw [arrowsOutMap_left]
      exact mono_endMap _ _ _
    refine (isLocalAlong_iff_restricts _ hW).1 ?_
    have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp
        (endMap T.hom π.left (Over.w π)) :=
      MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
        (isPullback_endMap T.hom π.left (Over.w π)).flip hπ
    have hsec : endMap T.hom σ hσS ≫ endMap T.hom π.left (Over.w π) = 𝟙 _ := by
      refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, endMap_point, endMap_point, Category.id_comp]
      · rw [Category.assoc, endMap_arrow, endMap_arrow, Category.id_comp]
      · rw [Category.assoc, endMap_end, reassoc_of% endMap_end, hσ, Category.comp_id,
          Category.id_comp]
    obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hp hsec
    refine SSet.isLocalAlong_of_homotopyInverse hW _ ((arrowsOutMap π).app T)
      (fst _ _) (ι₀_fst _) ?_ rfl H hH₀ ?_ ?_
    · rw [ι₁_fst, arrowsOutMap_left, arrowsOutMap_left]
      exact hsec.symm
    · rw [arrowsOutMap_left, arrowsOutMap_left]
      exact hH₁
    · rw [← Over.w ((arrowsOutMap π).app T), arrowsOutMap_left, reassoc_of% hH]
      rfl
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := N') hW)
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := N) hW)
  refine IsEquivalence.of_comp_right (isEquivalence_of_trivialFibration (precomp s W).left
    fun n => hs _ (MorphismProperty.monomorphisms.infer_property _)) ?_
  have hid : s ≫ π = 𝟙 N := Over.OverMorphism.ext hσ
  have e : precomp π W ≫ precomp s W = 𝟙 _ := by
    refine hom_ext_adjunctMap ?_
    rw [← precomp_comp', hid, ← Category.id_comp (precomp (𝟙 N) W), adjunctMap_precomp]
    refine (congrArg (· ≫ adjunctMap _) (?_ : endMap _ _ _ = 𝟙 _)).trans (Category.id_comp _)
    refine triples_ext ?_ ?_ ?_
    · rw [endMap_point, Category.id_comp]
    · rw [endMap_arrow, Category.id_comp]
    · rw [endMap_end, Category.id_comp]
      exact Category.comp_id _
  rw [← Over.comp_left, e]
  exact isEquivalence_identity _

/-- **Restriction to the colimit of a sequence of monomorphisms is affine when restriction to
its stages is.** -/
theorem isAffineMorphism_precomp_of_isColimit {B : SSet.{u}} [Quasicategory B] {v : S ⟶ B}
    (hv : leftFibrations v)
    (hgraph : ∀ (P : SSet.{u}) [∀ m, Small.{w} (P.obj m)] [P.HasDimensionLT 2] (p : P ⟶ B),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    {F : ℕ ⥤ SSet.{u}} (hmono : ∀ n : ℕ, Mono (F.map (homOfLE n.le_succ))) {c : Cocone F}
    (hc : IsColimit c) [∀ n, Mono (c.ι.app n)] (z : c.pt ⟶ S) (hW : leftFibrations W.hom)
    (haff : ∀ n, IsAffineMorphism (precomp
      (Over.homMk (U := Over.mk (c.ι.app n ≫ z)) (V := Over.mk (𝟙 S)) (c.ι.app n ≫ z)
        (Category.comp_id _)) W).left) :
    IsAffineMorphism (precomp
      (Over.homMk (U := Over.mk z) (V := Over.mk (𝟙 S)) z (Category.comp_id _)) W).left := by
  let Fn : ℕ → Over S := fun n => Over.mk (c.ι.app n ≫ z)
  let a : ∀ n, Fn n ⟶ Fn (n + 1) := fun n => Over.homMk (F.map (homOfLE n.le_succ))
    (c.w_assoc (homOfLE n.le_succ) z)
  let j : ∀ n, Fn n ⟶ Over.mk z := fun n => Over.homMk (c.ι.app n) rfl
  have hMF : ∀ N : Over S, leftFibrations ((mappingFibration N W).hom ≫ v) := fun N =>
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ (leftFibrations_hom hW) hv
  have haj : ∀ n, a n ≫ j (n + 1) = j n := fun n =>
    Over.OverMorphism.ext (c.w (homOfLE n.le_succ))
  refine isAffineMorphism_of_tower hgraph
    (fun n => (mappingFibration (Fn n) W).hom ≫ v) (fun n => hMF _)
    (fun n => (precomp (a n) W).left)
    (fun n => have : Mono (a n).left := hmono n; leftFibrations_precomp _ hW)
    (fun n => Over.w_assoc _ _) (hMF _) (fun n => (precomp (j n) W).left)
    (fun n => have : Mono (j n).left := inferInstanceAs (Mono (c.ι.app n))
      leftFibrations_precomp _ hW)
    (fun n => Over.w_assoc _ _) (fun n => by rw [← Over.comp_left, ← precomp_comp', haj])
    ?_ ?_ (hMF _) _ (Over.w_assoc _ _) fun n => ?_
  · intro Z y hy
    let T : Over S := Over.mk (y 0 ≫ (mappingFibration (Fn 0) W).hom)
    have hyS : ∀ n, y n ≫ (mappingFibration (Fn n) W).hom = T.hom := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih, ← hy n, Category.assoc, Over.w]
    let g : ∀ n, T ⟶ mappingFibration (Fn n) W := fun n => Over.homMk (y n) (hyS n)
    have hg : ∀ n, g (n + 1) ≫ precomp (a n) W = g n := fun n => Over.OverMorphism.ext (hy n)
    obtain ⟨w, hw, -⟩ := existsUnique_desc_endMap T.hom hc z (fun n => adjunctMap (g n))
      fun n => (adjunctMap_precomp (a n) (g (n + 1))).symm.trans (congrArg adjunctMap (hg n))
    let w' : (arrowsOut (Over.mk z)).obj T ⟶ W := Over.homMk w (by
      obtain ⟨_, -, huniq⟩ := existsUnique_desc_endMap T.hom hc z
        (fun n => arrowTriples.hom T.hom (Fn n).hom) fun n => endMap_hom T.hom _ _
      refine (huniq _ fun n => ?_).trans (huniq _ fun n => ?_).symm
      · rw [reassoc_of% (hw n)]
        exact adjunctMap_hom (g n)
      · exact endMap_hom T.hom (c.ι.app n) rfl)
    refine ⟨(ofAdjunct w').left, fun n => ?_⟩
    refine congrArg CommaMorphism.left
      (hom_ext_adjunctMap (f := ofAdjunct w' ≫ precomp (j n) W) (g := g n) ?_)
    rw [adjunctMap_precomp, adjunctMap_ofAdjunct]
    exact hw n
  · intro Z f g h
    have hfg : g ≫ (mappingFibration (Over.mk z) W).hom =
        f ≫ (mappingFibration (Over.mk z) W).hom := by
      simpa only [Category.assoc, Over.w] using
        (congrArg (· ≫ (mappingFibration (Fn 0) W).hom) (h 0)).symm
    let T : Over S := Over.mk (f ≫ (mappingFibration (Over.mk z) W).hom)
    let f' : T ⟶ mappingFibration (Over.mk z) W := Over.homMk f rfl
    let g' : T ⟶ mappingFibration (Over.mk z) W := Over.homMk g hfg
    refine congrArg CommaMorphism.left (hom_ext_adjunctMap (f := f') (g := g') ?_)
    have hn : ∀ n, endMap T.hom (c.ι.app n) rfl ≫ adjunctMap f' =
        endMap T.hom (c.ι.app n) rfl ≫ adjunctMap g' := fun n => by
      refine ((adjunctMap_precomp (j n) f').symm.trans ?_).trans (adjunctMap_precomp (j n) g')
      exact congrArg adjunctMap (Over.OverMorphism.ext (h n))
    obtain ⟨_, -, huniq⟩ := existsUnique_desc_endMap T.hom hc z
      (fun n => endMap T.hom (c.ι.app n) rfl ≫ adjunctMap g') fun n => by
        rw [← Category.assoc]
        exact congrArg (· ≫ _) (endMap_comp_endMap T.hom (a n) (j (n + 1)) (j n) (haj n))
    exact (huniq _ hn).trans (huniq _ fun _ => rfl).symm
  · rw [← Over.comp_left, ← precomp_comp']
    convert haff n using 3
    exact Over.OverMorphism.ext rfl

/-- **Restriction to a part that is trivially fibred over by the colimit of a sequence is affine
when restriction to the stages is.** -/
theorem isAffineMorphism_partInclusion_of_isColimit {B : SSet.{u}} [Quasicategory B] {v : S ⟶ B}
    (hv : leftFibrations v)
    (hgraph : ∀ (P : SSet.{u}) [∀ m, Small.{w} (P.obj m)] [P.HasDimensionLT 2] (p : P ⟶ B),
      ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
    {F : ℕ ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) {D : S.Subcomplex} (t : c.pt ⟶ D)
    (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t) (hW : leftFibrations W.hom)
    (haff : ∀ n, IsAffineMorphism (precomp
      (Over.homMk (U := Over.mk (c.ι.app n ≫ t ≫ D.ι)) (V := Over.mk (𝟙 S))
        (c.ι.app n ≫ t ≫ D.ι) (Category.comp_id _)) W).left) :
    IsAffineMorphism (precomp (partInclusion D) W).left := by
  obtain ⟨G, φ, hmono, hφ⟩ := exists_mono_replacement F
  let d := colimit.cocone G
  have hd : IsColimit d := colimit.isColimit G
  let m : d.pt ⟶ c.pt := hd.desc ((Cocone.precompose φ).obj c)
  have hm : ∀ n, d.ι.app n ≫ m = φ.app n ≫ c.ι.app n := fun n => hd.fac _ n
  have hmt : (MorphismProperty.monomorphisms SSet.{u}).rlp m := by
    rw [SSet.rlp_monomorphisms]
    exact CobordismProgram.rlp_boundary_of_isColimit φ
      (fun n => by rw [← SSet.rlp_monomorphisms]; exact hφ n) hd hc m hm
  have : ∀ n, Mono (d.ι.app n) := fun n => by
    refine mono_ι_of_isColimit hd hmono n
  let π : Over.mk (m ≫ t ≫ D.ι) ⟶ Over.mk D.ι :=
    Over.homMk (m ≫ t) (Category.assoc _ _ _)
  have hπ : (MorphismProperty.monomorphisms SSet.{u}).rlp π.left :=
    (MorphismProperty.monomorphisms SSet.{u}).rlp.comp_mem _ _ hmt ht
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := Over.mk D.ι) hW)
  have := quasicategory_of_leftFibrations (leftFibrations_hom (N := Over.mk (m ≫ t ≫ D.ι)) hW)
  refine IsAffineMorphism.of_comp_isEquivalence ?_ (isEquivalence_precomp_of_rlp π hπ hW)
  rw [← Over.comp_left, ← precomp_comp']
  convert isAffineMorphism_precomp_of_isColimit (W := W) hv hgraph hmono hd (m ≫ t ≫ D.ι) hW
    (fun n => ?_) using 3
  · exact Over.OverMorphism.ext (Category.assoc _ _ _)
  · let ψ : Over.mk (d.ι.app n ≫ m ≫ t ≫ D.ι) ⟶ Over.mk (c.ι.app n ≫ t ≫ D.ι) :=
      Over.homMk (φ.app n) (by rw [reassoc_of% (hm n)]; rfl)
    have := quasicategory_of_leftFibrations
      (leftFibrations_hom (N := Over.mk (c.ι.app n ≫ t ≫ D.ι)) hW)
    have := quasicategory_of_leftFibrations
      (leftFibrations_hom (N := Over.mk (d.ι.app n ≫ m ≫ t ≫ D.ι)) hW)
    have hn := (haff n).comp
      (isAffineMorphism_of_isEquivalence (isEquivalence_precomp_of_rlp (W := W) ψ (hφ n) hW))
    rw [← Over.comp_left, ← precomp_comp'] at hn
    convert hn using 3
    refine Over.OverMorphism.ext ?_
    simp only [ψ, Over.comp_left, Over.homMk_left]
    rw [reassoc_of% (hm n)]

end LanglandsSpectral

end
