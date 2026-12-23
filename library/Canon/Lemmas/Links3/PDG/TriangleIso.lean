import Canon.Lemmas.FurtherTheory.PDGTriangle.Maps

/-!
# Isomorphisms of exact triangles of p-DG modules

A morphism of p-DG modules that becomes invertible in the derived category is a quasi-isomorphism,
and exact triangles with isomorphic first maps have isomorphic third terms.

## Main results

* `PDG.isQuasiIso_of_isIso_toDerivedMap`: the quasi-isomorphisms are saturated.
* `PDG.nonempty_iso_of_isExactTriple`: the third term of an exact triangle is determined by the
  first map.
-/

noncomputable section

open CategoryTheory FurtherTheory.PDGTriangle

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N M' N' : Mod A}

omit [Fact p.Prime] [CharP k p] in
/-- A quasi-isomorphism to a contractible module has a contractible source. -/
theorem IsQuasiIso.isNullHomotopic_id {f : M ⟶ N} (hf : IsQuasiIso f)
    (hN : IsNullHomotopic k (M := N) (N := N) fun x => x) :
    IsNullHomotopic k (M := M) (N := M) fun x => x := by
  obtain ⟨g, hg, hgd, hl, -⟩ := hf
  have h := (hN.comp_left g hg hgd).comp_right (Mod.Hom.base f) f.map_mem f.map_d
  exact (h.sub hl).congr fun x => sub_sub_cancel (g (f.toLinearMap x)) x

/-- A morphism of cones that is a quasi-isomorphism on the target and on the source is one. -/
theorem isQuasiIso_of_cone {u : M ⟶ N} {u' : M' ⟶ N'} {a : M ⟶ M'} {b : N ⟶ N'}
    {c : Mod.cone u ⟶ Mod.cone u'} (h₁ : Mod.coneIncl u ≫ c = b ≫ Mod.coneIncl u')
    (h₂ : c ≫ Mod.coneProj u' = Mod.coneProj u ≫ Mod.suspensionMap a) (ha : IsQuasiIso a)
    (hb : IsQuasiIso b) : IsQuasiIso c := by
  refine (isQuasiIso_iff_cone c).2 ?_
  let ι : Mod.cone b ⟶ Mod.cone c := Mod.coneMap (Mod.coneIncl u) (Mod.coneIncl u') h₁
  let v : Mod.cone c ⟶ Mod.cone (Mod.suspensionMap a) :=
    Mod.coneMap (Mod.coneProj u) (Mod.coneProj u') h₂.symm
  let r : (Mod.cone c).carrier →ₗ[k] (Mod.cone b).carrier :=
    (LinearMap.fst k N'.carrier (Fin (p - 1) → M'.carrier)).prodMap
      ((LinearMap.fst k N.carrier (Fin (p - 1) → M.carrier)).compLeft (Fin (p - 1)))
  let s (X Y : Mod A) (w : X ⟶ Y) : (Mod.suspension X).carrier →ₗ[k] (Mod.cone w).carrier :=
    (0 : (Mod.zero A).carrier →ₗ[k] Y.carrier).prodMap LinearMap.id
  let σ : (Mod.cone (Mod.suspensionMap a)).carrier →ₗ[k] (Mod.cone c).carrier :=
    (s M' N' u').prodMap ((s M N u).compLeft (Fin (p - 1)))
  refine IsQuasiIso.isNullHomotopic_id (f := v) (isQuasiIso_splitEpi (ι := ι) (v := v) (r := r)
    (σ := σ) ?_ ?_ ?_ ?_ ?_ ((isQuasiIso_iff_cone b).1 hb))
    ((isQuasiIso_iff_cone _).1 (Mod.isQuasiIso_suspensionMap ha))
  · exact fun i y hy => Submodule.mem_prod.2
      ⟨(Submodule.mem_prod.1 (Submodule.mem_prod.1 hy).1).1, Submodule.mem_pi.2 fun j hj =>
        (Submodule.mem_prod.1 (Submodule.mem_pi.1 (Submodule.mem_prod.1 hy).2 j hj)).1⟩
  · exact fun i z hz => Submodule.mem_prod.2
      ⟨Submodule.mem_prod.2 ⟨zero_mem _, (Submodule.mem_prod.1 (Submodule.mem_prod.1 hz).1).2⟩,
        Submodule.mem_pi.2 fun j hj => Submodule.mem_prod.2 ⟨zero_mem _,
          (Submodule.mem_prod.1 (Submodule.mem_pi.1 (Submodule.mem_prod.1 hz).2 j hj)).2⟩⟩
  · exact fun _ => rfl
  · exact fun _ => Prod.ext (Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)
      (funext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero A).carrier) _ _) rfl)
  · exact fun y => Prod.ext (Prod.ext (add_zero y.1.1) (zero_add y.1.2))
      (funext fun j => Prod.ext (add_zero (y.2 j).1) (zero_add (y.2 j).2))

omit [Fact p.Prime] [CharP k p] in
/-- A morphism homotopic to a quasi-isomorphism is one. -/
theorem IsQuasiIso.of_homotopic {f f' : M ⟶ N} (hf : IsQuasiIso f')
    (h : (toHomotopy A).map f = (toHomotopy A).map f') : IsQuasiIso f := by
  obtain ⟨g, hg, hgd, hl, hr⟩ := hf
  have h' := ((functor_map_eq_iff _ _).1 h).base
  refine ⟨g, hg, hgd, ((h'.comp_left g hg hgd).add hl).congr fun m => ?_,
    ((h'.comp_right g hg hgd).add hr).congr fun n => ?_⟩
  · simp
  · simp

/-- The morphisms of the derived category are fractions of morphisms of modules. -/
theorem exists_fraction (ψ : toDerived M ⟶ toDerived N) :
    ∃ (P : Mod A) (f : M ⟶ P) (s : N ⟶ P), IsQuasiIso s ∧
      ψ ≫ toDerivedMap s = toDerivedMap f := by
  obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction (derivedQ A) (quasiIso A) ψ
  obtain ⟨f, hf⟩ := (toHomotopy A).map_surjective φ.f
  obtain ⟨s, hs, hs'⟩ := φ.hs
  exact ⟨φ.Y'.as, f, s, hs, (congrArg (φ.map _ _ ≫ (derivedQ A).map ·) hs').trans
    ((φ.map_comp_map_s _ _).trans (congrArg (derivedQ A).map hf.symm))⟩

/-- Morphisms of modules that agree in the derived category are homotopic after composing them with
a quasi-isomorphism. -/
theorem exists_comp_eq {f g : M ⟶ N} (h : toDerivedMap f = toDerivedMap g) :
    ∃ (P : Mod A) (s : N ⟶ P), IsQuasiIso s ∧
      (toHomotopy A).map (f ≫ s) = (toHomotopy A).map (g ≫ s) := by
  obtain ⟨P, _, ⟨s, hs, rfl⟩, h'⟩ :=
    (MorphismProperty.map_eq_iff_postcomp (derivedQ A) (quasiIso A) _ _).1 h
  exact ⟨P.as, s, hs, ((toHomotopy A).map_comp _ _).trans
    (h'.trans ((toHomotopy A).map_comp _ _).symm)⟩

/-- A morphism that becomes invertible in the derived category is a quasi-isomorphism after
composing it with a suitable one, which becomes invertible too. -/
theorem exists_isQuasiIso_comp {f : M ⟶ N} (hf : IsIso (toDerivedMap f)) :
    ∃ (P : Mod A) (g : N ⟶ P), IsQuasiIso (f ≫ g) ∧ IsIso (toDerivedMap g) := by
  obtain ⟨P, g, s, hs, h⟩ := exists_fraction (inv (toDerivedMap f))
  obtain ⟨Q, t, ht, hst⟩ := exists_comp_eq (f := f ≫ g) (g := s) (by
    rw [toDerivedMap_comp, ← h, IsIso.hom_inv_id_assoc])
  refine ⟨Q, g ≫ t, (hs.comp ht).of_homotopic (by rwa [← Category.assoc]), ?_⟩
  have := isIso_toDerivedMap hs
  have := isIso_toDerivedMap ht
  rw [toDerivedMap_comp, ← h]
  infer_instance

/-- **A morphism of p-DG modules that becomes invertible in the derived category is a
quasi-isomorphism.** -/
theorem isQuasiIso_of_isIso_toDerivedMap {f : M ⟶ N} (hf : IsIso (toDerivedMap f)) :
    IsQuasiIso f := by
  obtain ⟨P, g, ⟨e, he, hed, hel, her⟩, hg⟩ := exists_isQuasiIso_comp hf
  obtain ⟨Q, h, ⟨j, hj, hjd, hjl, -⟩, -⟩ := exists_isQuasiIso_comp hg
  let i := e.comp (Mod.Hom.base g)
  have hi : ∀ d, ∀ n ∈ N.grading d, i n ∈ M.grading d := fun d n hn => he d _ (g.map_mem d n hn)
  have hid : ∀ n, i (N.d n) = M.d (i n) := fun n =>
    (congrArg e (g.map_d n)).trans (hed _)
  refine isQuasiIso_of_left_of_right hi hid hi hid hel ?_
  have h₁ := hjl.comp_right ((Mod.Hom.base f).comp i) (fun d n hn => f.map_mem d _ (hi d n hn))
    fun n => (congrArg f.toLinearMap (hid n)).trans (f.map_d _)
  have h₂ := (her.comp_right (Mod.Hom.base g) g.map_mem g.map_d).comp_left
    (j.comp (Mod.Hom.base h)) (fun d n hn => hj d _ (h.map_mem d n hn))
    fun n => (congrArg j (h.map_d n)).trans (hjd _)
  refine ((h₁.neg.add h₂).add hjl).congr fun n => ?_
  change -(j (h.toLinearMap (g.toLinearMap (f.toLinearMap (i n)))) - f.toLinearMap (i n)) +
      j (h.toLinearMap (g.toLinearMap (f.toLinearMap (i n)) - g.toLinearMap n)) +
      (j (h.toLinearMap (g.toLinearMap n)) - n) = f.toLinearMap (i n) - n
  rw [map_sub, map_sub]
  abel

/-- A square of quasi-isomorphisms that commutes up to homotopy gives isomorphic cones. -/
theorem nonempty_toDerived_cone_iso {u : M ⟶ N} {u' : M' ⟶ N'} {a : M ⟶ M'} {b : N ⟶ N'}
    (h : (toHomotopy A).map (u ≫ b) = (toHomotopy A).map (a ≫ u')) (ha : IsQuasiIso a)
    (hb : IsQuasiIso b) : Nonempty (toDerived (Mod.cone u) ≅ toDerived (Mod.cone u')) := by
  obtain ⟨c, h₁, h₂⟩ := exists_coneMap a b h
  have := isIso_toDerivedMap (isQuasiIso_of_cone h₁ h₂ ha hb)
  exact ⟨asIso (toDerivedMap c)⟩

/-- The isomorphisms of the derived category are fractions of quasi-isomorphisms of modules. -/
theorem exists_isQuasiIso_fraction (a : toDerived M ≅ toDerived N) :
    ∃ (P : Mod A) (f s : _), IsQuasiIso (M := M) (N := P) f ∧ IsQuasiIso (M := N) (N := P) s ∧
      a.hom ≫ toDerivedMap s = toDerivedMap f := by
  obtain ⟨P, f, s, hs, h⟩ := exists_fraction a.hom
  refine ⟨P, f, s, isQuasiIso_of_isIso_toDerivedMap ?_, hs, h⟩
  have := isIso_toDerivedMap hs
  rw [← h]
  infer_instance

/-- Morphisms of modules that are isomorphic in the derived category have isomorphic cones there. -/
theorem nonempty_toDerived_cone_iso_of_iso {u : M ⟶ N} {u' : M' ⟶ N'}
    (a : toDerived M ≅ toDerived M') (b : toDerived N ≅ toDerived N')
    (h : toDerivedMap u ≫ b.hom = a.hom ≫ toDerivedMap u') :
    Nonempty (toDerived (Mod.cone u) ≅ toDerived (Mod.cone u')) := by
  obtain ⟨P, f, s, hf, hs, hfs⟩ := exists_isQuasiIso_fraction a
  obtain ⟨C, t, v, ht, htv⟩ := exists_isQuasiIso_pushout hs u'
  have htv : (toHomotopy A).map (u' ≫ t) = (toHomotopy A).map (s ≫ v) :=
    (functor_map_eq_iff _ _).2 htv
  have := isIso_toDerivedMap ht
  obtain ⟨R, g, r, hg, hr, hgr⟩ := exists_isQuasiIso_fraction (b ≪≫ asIso (toDerivedMap t))
  obtain ⟨Q, q, hq, hq'⟩ := exists_comp_eq (f := u ≫ g) (g := f ≫ v ≫ r) (by
    have h' : toDerivedMap u' ≫ toDerivedMap t = toDerivedMap s ≫ toDerivedMap v := by
      rw [← toDerivedMap_comp, ← toDerivedMap_comp]
      exact congrArg (derivedQ A).map htv
    rw [toDerivedMap_comp, ← hgr, Iso.trans_hom, asIso_hom, Category.assoc, reassoc_of% h,
      reassoc_of% h', reassoc_of% hfs, ← toDerivedMap_comp, ← toDerivedMap_comp])
  obtain ⟨e₁⟩ := nonempty_toDerived_cone_iso (u := u) (u' := v ≫ r ≫ q) (a := f) (b := g ≫ q)
    (by simpa only [Category.assoc] using hq') hf (hg.comp hq)
  obtain ⟨e₂⟩ := nonempty_toDerived_cone_iso (u := v) (u' := v ≫ r ≫ q) (a := 𝟙 P) (b := r ≫ q)
    (by rw [Category.id_comp]) (isQuasiIso_id P) (hr.comp hq)
  obtain ⟨e₃⟩ := nonempty_toDerived_cone_iso htv hs ht
  exact ⟨e₁ ≪≫ e₂.symm ≪≫ e₃.symm⟩

/-- **The third term of an exact triangle is determined by the first map.** -/
theorem nonempty_iso_of_isExactTriple {X Y Z X' Y' Z' : DerivedCategory A} {f : X ⟶ Y} {g : Y ⟶ Z}
    {w : Z ⟶ (DerivedCategory.suspension A).obj X} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {w' : Z' ⟶ (DerivedCategory.suspension A).obj X'} (h : IsExactTriple f g w)
    (h' : IsExactTriple f' g' w') (a : X ≅ X') (b : Y ≅ Y') (hab : f ≫ b.hom = a.hom ≫ f') :
    Nonempty (Z ≅ Z') := by
  obtain ⟨M, N, u, a₁, b₁, c₁, h₁, -, -⟩ := h
  obtain ⟨M', N', u', a₂, b₂, c₂, h₂, -, -⟩ := h'
  obtain ⟨e⟩ := nonempty_toDerived_cone_iso_of_iso (u := u) (u' := u') (a₁.symm ≪≫ a ≪≫ a₂)
    (b₁.symm ≪≫ b ≪≫ b₂) (by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id_assoc, reassoc_of% hab, h₂])
  exact ⟨c₁ ≪≫ e ≪≫ c₂.symm⟩

end PDG
