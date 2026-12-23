import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.FurtherTheory.PointDefects.Rest

/-!
# Pieces of pieces

A piece of a bordism that contains a smaller piece: the rest of the bordism around the small piece
is the rest of the large piece around it, followed by the rest around the large piece.

* `FurtherTheory.map_sumMap`: a disjoint union, renamed on each of its summands.
* `FurtherTheory.complex_rest`: the complex of the rest around a piece.
* `FurtherTheory.whisker_comp_rest`: what lies between two pieces, followed by the rest around the
  larger one, is the rest around the smaller one.
* `FurtherTheory.eq_of_isInsertion`: what is left around a piece is determined by the piece.
* `FurtherTheory.rest_nested`: the rest around a piece of a piece.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {M N S L A : DefectObj E}
  {P : DefectBordism M N} {B : DefectBordism (DefectObj.empty E) S}
  {T : DefectBordism (DefectObj.empty E) L} {f g : ℕ → ℕ} {R K : StratifiedComplex E.Label 0}

/-- Two maps on the vertices of the two summands of a disjoint union. -/
def sumMap (a b : ℕ → ℕ) (x : ℕ) : ℕ := if x % 2 = 0 then a (x / 2) else b (x / 2)

theorem sumMap_two_mul (a b : ℕ → ℕ) (x : ℕ) : sumMap a b (2 * x) = a x := by
  simp [sumMap]

theorem sumMap_two_mul_add_one (a b : ℕ → ℕ) (x : ℕ) : sumMap a b (2 * x + 1) = b x := by
  simp [sumMap, show (2 * x + 1) / 2 = x by omega]

/-- A disjoint union, renamed on each of its summands. -/
theorem map_sumMap {X Y : StratifiedComplex E.Label 0} {a b : ℕ → ℕ}
    (ha : Set.InjOn a X.vertices) (hb : Set.InjOn b Y.vertices)
    (h : ∀ x ∈ X.vertices, ∀ y ∈ Y.vertices, a x ≠ b y) :
    Set.InjOn (sumMap a b) ((X.map (2 * ·)).union (Y.map (2 * · + 1))).vertices ∧
      ((X.map (2 * ·)).union (Y.map (2 * · + 1))).map (sumMap a b) =
        (X.map a).union (Y.map b) := by
  have hi : Set.InjOn (sumMap a b) ((X.map (2 * ·)).vertices ∪ (Y.map (2 * · + 1)).vertices) := by
    rw [vertices_map (injOn_two_mul _), vertices_map (injOn_two_mul_add_one _)]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) he <;>
      simp only [sumMap_two_mul, sumMap_two_mul_add_one] at he ⊢
    · rw [ha hx hy he]
    · exact absurd he (h x hx y hy)
    · exact absurd he.symm (h y hy x hx)
    · rw [hb hx hy he]
  exact ⟨hi.mono vertices_union.le, (map_two_union hi).trans (congrArg₂ _
    (congrArg _ (funext (sumMap_two_mul a b))) (congrArg _ (funext (sumMap_two_mul_add_one a b))))⟩

/-- Where the vertices of the cylinder on one of two summands go in the rest around a piece, the
upper end being glued by `m`. -/
def stem (e : ℕ) (m : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p % 3 = 0 then 3 * (3 * (2 * (p / 3) + e) + 2)
  else if p % 3 = 2 then 3 * m (p / 3) + 2 else 3 * (2 * (p / 3) + e) + 1

theorem stem_low (e : ℕ) (m : ℕ → ℕ) (v : ℕ) :
    stem e m (3 * v) = 3 * (3 * (2 * v + e) + 2) := by
  simp [stem]

theorem stem_high (e : ℕ) (m : ℕ → ℕ) (v : ℕ) : stem e m (3 * v + 2) = 3 * m v + 2 := by
  simp [stem, show (3 * v + 2) % 3 = 2 by omega, show (3 * v + 2) / 3 = v by omega]

theorem stem_mod (e : ℕ) (m : ℕ → ℕ) (p : ℕ) : stem e m p % 3 = p % 3 := by
  simp only [stem]
  split_ifs <;> omega

theorem collarMap_remainder (i f o : ℕ → ℕ) (p : ℕ) :
    Prebordism.collarMap (Prebordism.cylinder (M.tensor S))
        (DefectBordism.remainder M N S R i f o) (Prebordism.levelMap (2 * ·) p) = stem 0 i p ∧
      Prebordism.collarMap (Prebordism.cylinder (M.tensor S))
        (DefectBordism.remainder M N S R i f o) (Prebordism.levelMap (2 * · + 1) p) =
          stem 1 f p := by
  have h0 : ∀ q, (3 * (2 * q) + 2) / 3 = 2 * q := fun q => by omega
  have h1 : ∀ q, (3 * (2 * q + 1) + 2) / 3 = 2 * q + 1 := fun q => by omega
  have h2 : ∀ q, (2 * q + 1) / 2 = q := fun q => by omega
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h <;>
    simp [Prebordism.collarMap, Prebordism.levelMap, stem, Prebordism.cylinder,
      DefectBordism.remainder, h, h0, h1, h2]

/-- The complex of the rest: a cylinder on the incoming end, one on the boundary of the piece, and
what is left of the complex. -/
theorem complex_rest (h : IsInsertion P B f R) :
    (rest h).complex = (((Prebordism.prism M.complex).map (stem 0 P.inMap)).union
      ((Prebordism.prism S.complex).map (stem 1 f))).union (R.map (3 * · + 2)) ∧
    Set.InjOn (stem 0 P.inMap) (Prebordism.prism M.complex).vertices ∧
    Set.InjOn (stem 1 f) (Prebordism.prism S.complex).vertices := by
  have hc := Prebordism.injOn_collarMap (Prebordism.hasEnds_cylinder (M.tensor S))
    h.hasEnds_remainder
  have e₀ : StrictMono fun x : ℕ => 2 * x := fun a b h => by simp only; omega
  have e₁ : StrictMono fun x : ℕ => 2 * x + 1 := fun a b h => by simp only; omega
  have i₀ := (Prebordism.injective_levelMap e₀).injOn (s := (Prebordism.prism M.complex).vertices)
  have i₁ := (Prebordism.injective_levelMap e₁).injOn (s := (Prebordism.prism S.complex).vertices)
  rw [Prebordism.prism_tensor, vertices_union] at hc
  have h₀ := hc.mono Set.subset_union_left
  have h₁ := hc.mono Set.subset_union_right
  rw [vertices_map i₀] at h₀
  rw [vertices_map i₁] at h₁
  have k₀ := funext fun p => (collarMap_remainder (M := M) (N := N) (S := S) (R := R) P.inMap f
    P.outMap p).1
  have k₁ := funext fun p => (collarMap_remainder (M := M) (N := N) (S := S) (R := R) P.inMap f
    P.outMap p).2
  refine ⟨congrArg (StratifiedComplex.union · (R.map (3 * · + 2))) ?_,
    k₀ ▸ h₀.comp i₀ (Set.mapsTo_image _ _), k₁ ▸ h₁.comp i₁ (Set.mapsTo_image _ _)⟩
  rw [Prebordism.prism_tensor, StratifiedComplex.map_union hc, map_map i₀ h₀, map_map i₁ h₁]
  exact congrArg₂ _ (congrArg _ k₀) (congrArg _ k₁)

/-- **What lies between two pieces**, followed by the rest around the larger one, is the rest around
the smaller one: here `Y` is a cylinder on the boundary of the smaller piece together with `K`, the
part of the larger piece outside the smaller one. -/
theorem whisker_comp_rest (hB : IsInsertion P B f R) (hT : IsInsertion P T g (K.union R))
    (hK : K.faces ⊆ (B.complex.map f).faces)
    (hg : ∀ t ∈ L.complex.faces, t.image g ∈ (B.complex.map f).faces) (Y : DefectBordism A S)
    {α r : ℕ → ℕ} (hα : Set.InjOn α A.complex.vertices) (hL : L.complex = A.complex.map α)
    (hr : Set.InjOn r Y.complex.vertices)
    (hc : Y.complex.map r =
      ((Prebordism.prism L.complex).map (stem 1 g)).union (K.map (3 * · + 2)))
    (hi : ∀ v ∈ A.complex.vertices, r (Y.inMap v) = stem 1 g (3 * α v))
    (ho : ∀ v ∈ S.complex.vertices, r (Y.outMap v) = 3 * f v + 2) :
    M ◁ Y.toHom ≫ (rest hB).toHom = M ◁ DefectObj.renameHom α hα hL ≫ (rest hT).toHom := by
  have hV := hB.hasEnds_remainder
  have hX := Prebordism.hasEnds_cylinder (M.tensor S)
  have i3 := Prebordism.injOn_three_add_two
  obtain ⟨hcT, iM, iL⟩ := complex_rest hT
  let W := (DefectBordism.cylinder M).tensor Y
  have hW := W.hasEnds
  have hlev : ∀ {X : DefectObj E} {e : ℕ} {m : ℕ → ℕ} {s : Finset ℕ},
      s ∈ ((Prebordism.prism X.complex).map (stem e m)).faces → (∀ x ∈ s, x % 3 = 2) →
      ∃ t ∈ X.complex.faces, (t.image m).image (3 * · + 2) = s := fun {X e m s} hs h => by
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs
    obtain ⟨h1, h2, -⟩ := Prebordism.exists_of_level (N := X) ht (r := 2) fun p hp =>
      (stem_mod e m p).symm.trans (h _ (mem_image_of_mem _ hp))
    refine ⟨_, h1, ?_⟩
    conv_rhs => rw [← h2, image_image]
    rw [image_image]
    exact image_congr fun v _ => (stem_high e m v).symm
  -- the simplices between the pieces, away from the cylinder, lie in the larger piece
  have hY : ∀ s ∈ (Y.complex.map r).faces, (∀ x ∈ s, x % 3 = 2) →
      ∃ t ∈ (B.complex.map f).faces, t.image (3 * · + 2) = s := fun s hs h => by
    rw [hc, faces_union] at hs
    rcases hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := hlev hs h
      exact ⟨_, hg t ht, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs
      exact ⟨t, hK ht, rfl⟩
  have hsep : ∀ a ∈ (Prebordism.prism M.complex).vertices, ∀ b ∈ Y.complex.vertices,
      stem 0 P.inMap a ≠ r b := fun a ha b hb he => by
    have hb' : {r b} ∈ (Y.complex.map r).faces := (vertices_map hr).ge ⟨b, hb, rfl⟩
    have hm := stem_mod 0 P.inMap a
    rcases (show a % 3 = 2 ∨ a % 3 ≠ 2 by omega) with h | h
    · obtain ⟨t, ht, hts⟩ := hY _ hb' fun x hx => by
        rw [mem_singleton.1 hx, ← he, hm, h]
      obtain ⟨x, hx, hxb⟩ := mem_image.1 (hts.ge (mem_singleton_self _))
      obtain ⟨y, hy, rfl⟩ := (vertices_map hB.injOn).le (mem_vertices_of_mem ht hx)
      refine hB.notMem_in (mem_vertices_prism.1 ha) ⟨y, hy, ?_⟩
      have := stem_high 0 P.inMap (a / 3)
      rw [show 3 * (a / 3) + 2 = a by omega] at this
      omega
    · rw [hc, faces_union] at hb'
      rcases hb' with hb' | hb'
      · obtain ⟨x, -, hx⟩ := (vertices_map iL).le hb'
        have hm' := stem_mod 1 g x
        rw [← he] at hx
        simp only [stem] at hx hm hm'
        split_ifs at hx hm hm' <;> omega
      · have := Prebordism.mod_of_mem_map_three_add_two hb'
        omega
  obtain ⟨hq, hWq⟩ := map_sumMap iM hr hsep
  have hmid : ∀ v ∈ (M.tensor S).complex.vertices, sumMap (stem 0 P.inMap) r (W.outMap v) =
      3 * (DefectBordism.remainder M N S R P.inMap f P.outMap).inMap v + 2 := fun v hv => by
    rcases mem_vertices_tensor M S v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [DefectBordism.remainder_inMap_two_mul,
        show W.outMap (2 * a) = 2 * (3 * a + 2) from ite_two_mul _ _ a, sumMap_two_mul, stem_high]
    · rw [DefectBordism.remainder_inMap_two_mul_add_one,
        show W.outMap (2 * a + 1) = 2 * Y.outMap a + 1 from ite_two_mul_add_one _ _ a,
        sumMap_two_mul_add_one, ho a ha]
  have hα' := DefectObj.injOn_pairMap (Set.injOn_id M.complex.vertices) hα
  have hL' := DefectObj.complex_pairMap (Set.injOn_id M.complex.vertices)
    (StratifiedComplex.map_id (P := M.complex)).symm hα hL
  have hU : ((rest hT).toPrebordism.twistIn (M.tensor A) (pairMap id α)).IsoRelEnds
      (W.toPrebordism.comp (DefectBordism.remainder M N S R P.inMap f P.outMap)) := by
    refine Prebordism.isoRelEnds_union hW hV (Prebordism.isoRelEnds_comp_cylinder hW W.cone_out)
      (r := sumMap (stem 0 P.inMap) r) (r' := (3 * · + 2)) hq (i3 _) hmid (fun s hs hsR => ?_) ?_
      (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hsR
      have h3 : ∀ x ∈ t.image (3 * · + 2), x % 3 = 2 := fun x hx => by
        obtain ⟨y, -, rfl⟩ := mem_image.1 hx
        omega
      suffices h : ∃ w ∈ (M.tensor S).complex.faces, w.image
          (DefectBordism.remainder M N S R P.inMap f P.outMap).inMap = t by
        obtain ⟨w, hw, rfl⟩ := h
        refine ⟨w, hw, ?_⟩
        rw [image_image]
        exact image_congr fun v hv => hmid v (mem_vertices_of_mem hw hv)
      rcases (faces_union _ _).subset (hWq ▸ hs) with hs | hs
      · obtain ⟨w, hw, hwt⟩ := hlev hs h3
        refine ⟨w.image (2 * ·), (faces_union _ _).ge (Or.inl
          ((mem_faces_map (injOn_two_mul _)).2 ⟨w, hw, rfl⟩)), ?_⟩
        rw [← image_injective (Set.injOn_univ.1 (i3 _)) hwt, image_image]
        exact image_congr fun v _ => DefectBordism.remainder_inMap_two_mul R _ _ _ v
      · obtain ⟨w, hw, hwt⟩ := hY _ hs h3
        obtain rfl := image_injective (Set.injOn_univ.1 (i3 _)) hwt
        obtain ⟨w, hw', rfl, -⟩ := hB.meet.exists_image _ ht hw
        refine ⟨w.image (2 * · + 1), (faces_union _ _).ge (Or.inr
          ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨w, hw', rfl⟩)), ?_⟩
        rw [image_image]
        exact image_congr fun v _ => DefectBordism.remainder_inMap_two_mul_add_one R _ _ _ v
    · refine hcT.trans (Eq.trans ?_ (congrArg (StratifiedComplex.union · (R.map (3 * · + 2)))
        hWq.symm))
      rw [hc, StratifiedComplex.map_union (i3 _), StratifiedComplex.union_assoc,
        StratifiedComplex.union_assoc, StratifiedComplex.union_assoc]
    · show 3 * (3 * pairMap id α v + 2) = sumMap (stem 0 P.inMap) r (W.inMap v)
      rcases mem_vertices_tensor M A v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [show W.inMap (2 * a) = 2 * (3 * a) from ite_two_mul _ _ a, sumMap_two_mul, stem_low,
          pairMap_two_mul, id_eq, add_zero]
      · rw [show W.inMap (2 * a + 1) = 2 * Y.inMap a + 1 from ite_two_mul_add_one _ _ a,
          sumMap_two_mul_add_one, hi a ha, stem_low, pairMap_two_mul_add_one]
    · rfl
  have hA : ((rest hB).toPrebordism).IsoRelEnds ((Prebordism.cylinder (M.tensor S)).comp
      (DefectBordism.remainder M N S R P.inMap f P.outMap)) := Prebordism.isoRelEnds_attach hV
  have hUB := hU.trans ((Prebordism.isoRelEnds_absorb hW hV).symm.trans
    (Prebordism.IsoRelEnds.comp hW hW (hX.comp hV) (rest hB).hasEnds (.refl hW) hA.symm))
  have hM : M ◁ DefectObj.renameHom α hα hL = DefectObj.renameHom (pairMap id α) hα' hL' :=
    (congrArg (DefectObj.tensorMor · _) (DefectObj.id_eq_renameHom M)).trans
      (DefectObj.tensorMor_renameHom _ _ hα hL)
  rw [hM]
  exact (Quotient.sound ((Prebordism.renumber_comp_collarEquiv (rest hT).hasEnds hα' hL').trans
    (Prebordism.CollarEquiv.of_iso ((rest hT).hasEnds.twistIn hα' hL') (hW.comp (rest hB).hasEnds)
      hUB))).symm

/-- What is left of a bordism around a piece is determined by the piece. -/
theorem eq_of_isInsertion (h : IsInsertion P T g K) (hR : Sub R P.complex)
    (hcover : P.complex.faces ⊆ R.faces ∪ (T.complex.map g).faces)
    (hcap : ∀ s ∈ R.faces, s ∈ (T.complex.map g).faces → ∃ t ∈ L.complex.faces, t.image g = s)
    (hmem : ∀ t ∈ L.complex.faces, t.image g ∈ R.faces) : K = R := by
  have hK := h.sub_remainder
  have hKR : ∀ s, s ∈ K.faces ↔ s ∈ R.faces := fun s => by
    refine ⟨fun hs => ?_, fun hs => ?_⟩
    · refine (hcover (hK.mem_faces hs)).elim id fun hsT => ?_
      obtain ⟨t, ht, rfl, -⟩ := h.meet.exists_image s hs hsT
      exact hmem t ht
    · have hP := hR.mem_faces hs
      rw [h.complex_eq, faces_union] at hP
      refine hP.elim id fun hsT => ?_
      obtain ⟨t, ht, rfl⟩ := hcap s hs hsT
      exact h.image_mem t ht
  refine ext_of_isTop (fun s => ?_) fun s hs => ?_
  · by_cases hs : s ∈ K.faces
    · rw [← hK.label_eq s hs, hR.label_eq s ((hKR s).1 hs)]
    · rw [Option.not_isSome_iff_eq_none.1 hs,
        Option.not_isSome_iff_eq_none.1 fun h' => hs ((hKR s).2 h')]
  · rw [← hK.orient_eq s hs,
      hR.orient_eq s ((hR.isTop_iff ((hKR s).1 hs.mem_faces)).1 (hK.isTop hs))]

/-- **Pieces of pieces**: the rest around a piece `T` of a piece `B` is the rest of `B` around `T`,
followed by the rest around `B`. -/
theorem rest_nested {f' : ℕ → ℕ} {R' R'' : StratifiedComplex E.Label 0} (hB : IsInsertion P B f R)
    (hT : IsInsertion B T f' R') (h : IsInsertion P T (f ∘ f') R'') :
    (rest h).toHom = M ◁ ((λ_ L).inv ≫ (rest hT).toHom) ≫ (rest hB).toHom := by
  have i3 := Prebordism.injOn_three_add_two
  have sB : Sub (B.complex.map f) P.complex :=
    hB.complex_eq ▸ Sub.union_right hB.meet.label_eq hB.meet.orient_eq
  have sR' := hT.sub_remainder.map hB.injOn
  have hV : R'.vertices ∪ (T.complex.map f').vertices = B.complex.vertices := by
    rw [← vertices_union, ← hT.complex_eq]
  have hi := hV.symm ▸ hB.injOn
  have hT' : ∀ y ∈ T.complex.vertices, f' y ∈ B.complex.vertices := fun y hy =>
    hV.subset (Or.inr ((vertices_map hT.injOn).ge ⟨y, hy, rfl⟩))
  have hTB : T.complex.map (f ∘ f') = (T.complex.map f').map f := by
    refine (map_map hT.injOn (hB.injOn.mono ?_)).symm
    rintro _ ⟨y, hy, rfl⟩
    exact hT' y hy
  have hBf : B.complex.map f = (R'.map f).union (T.complex.map (f ∘ f')) := by
    rw [hTB, ← StratifiedComplex.map_union hi, ← hT.complex_eq]
  have hL : ∀ t ∈ L.complex.faces, t.image (f ∘ f') ∈ (R'.map f).faces := fun t ht =>
    (mem_faces_map (hi.mono Set.subset_union_left)).2 ⟨_, hT.image_mem t ht, image_image⟩
  obtain rfl : R'' = (R'.map f).union R := by
    refine eq_of_isInsertion h ((sR'.trans sB).union hB.sub_remainder) ?_ (fun s hs hsT => ?_)
      fun t ht => (faces_union _ _).ge (Or.inl (hL t ht))
    · rw [hB.complex_eq, hBf, faces_union, faces_union, faces_union]
      rintro s (hs | hs | hs)
      · exact Or.inl (Or.inr hs)
      · exact Or.inl (Or.inl hs)
      · exact Or.inr hs
    · rw [faces_union] at hs
      rcases hs with hs | hs
      · obtain ⟨t, ht, hts, -⟩ := (hT.meet.map hi).exists_image s hs (hTB ▸ hsT)
        exact ⟨t, ht, hts⟩
      · obtain ⟨t, ht, rfl, -⟩ := hB.meet.exists_image s hs
          (hBf ▸ (faces_union _ _).ge (Or.inr hsT))
        obtain ⟨x, hx⟩ := nonempty_of_mem_faces ht
        have hxS := mem_vertices_of_mem ht hx
        obtain ⟨w, hw, hwt⟩ := exists_of_mem_faces_map hsT
        obtain ⟨y, hy, hyx⟩ := mem_image.1 (hwt.ge (mem_image_of_mem f hx))
        have hyT := mem_vertices_of_mem hw hy
        refine absurd ⟨x, hxS, ?_⟩ (Set.disjoint_left.1 hT.disjoint_out ⟨y, hyT, rfl⟩)
        exact (hB.outMap_eq hxS).trans
          (hB.injOn (hT' y hyT) (hB.vertices_boundary hxS) hyx).symm
  have hcT : (rest hT).complex =
      ((Prebordism.prism L.complex).map (stem 1 f')).union (R'.map (3 * · + 2)) := by
    rw [(complex_rest hT).1, Prebordism.prism_empty, StratifiedComplex.map_empty,
      StratifiedComplex.empty_union]
  have iL := (complex_rest hT).2.2
  let r : ℕ → ℕ := fun y => if y % 3 = 2 then 3 * f (y / 3) + 2 else y
  have r2 : ∀ b, r (3 * b + 2) = 3 * f b + 2 := fun b => by
    simp [r, show (3 * b + 2) % 3 = 2 by omega, show (3 * b + 2) / 3 = b by omega]
  have hr : Set.InjOn r (((Prebordism.prism L.complex).map (stem 1 f')).vertices ∪
      (R'.map (3 * · + 2)).vertices) := by
    have hB' : ∀ y ∈ ((Prebordism.prism L.complex).map (stem 1 f')).vertices ∪
        (R'.map (3 * · + 2)).vertices, y % 3 = 2 → y / 3 ∈ B.complex.vertices := by
      rintro y (hy | hy) h2
      · obtain ⟨p, hp, rfl⟩ := (vertices_map iL).le hy
        have hm := stem_mod 1 f' p
        have hp' := stem_high 1 f' (p / 3)
        rw [show 3 * (p / 3) + 2 = p by omega] at hp'
        rw [hp', show (3 * f' (p / 3) + 2) / 3 = f' (p / 3) by omega]
        exact hT' _ (hT.vertices_boundary (mem_vertices_prism.1 hp))
      · obtain ⟨b, hb, rfl⟩ := (vertices_map (i3 _)).le hy
        rw [show (3 * b + 2) / 3 = b by omega]
        exact hV.subset (Or.inl hb)
    intro y hy z hz he
    simp only [r] at he
    split_ifs at he with h1 h2 h2
    · have := hB.injOn (hB' y hy h1) (hB' z hz h2) (by omega)
      omega
    · omega
    · omega
    · exact he
  have key := whisker_comp_rest hB h (fun s hs => sR'.mem_faces hs)
    (fun t ht => sR'.mem_faces (hL t ht)) (rest hT) (DefectObj.injOn_half_emptyTensor L)
    (DefectObj.complex_half_emptyTensor L) (r := r) (by rwa [hcT, vertices_union]) ?_ ?_ ?_
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, key]
    exact (whiskerLeft_inv_hom_assoc M (λ_ L) _).symm
  · rw [hcT, StratifiedComplex.map_union hr,
      map_map iL (hr.mono ((vertices_map iL).superset.trans Set.subset_union_left)),
      map_map (i3 _) (hr.mono ((vertices_map (i3 _)).superset.trans Set.subset_union_right)),
      map_map (hi.mono Set.subset_union_left) (i3 _)]
    refine congrArg₂ _ (congrArg _ (funext fun p => ?_)) (congrArg _ (funext r2))
    simp only [Function.comp_apply, stem]
    split_ifs with h0 h2
    · exact if_neg (by omega)
    · exact r2 _
    · exact if_neg (by omega)
  · intro v hv
    rw [stem_low, DefectObj.half_inverse_left L v hv]
    exact if_neg (by show 3 * (3 * v + 2) % 3 ≠ 2; omega)
  · exact fun v hv => (r2 _).trans (congrArg (fun x => 3 * f x + 2) (hB.outMap_eq hv))

end FurtherTheory
